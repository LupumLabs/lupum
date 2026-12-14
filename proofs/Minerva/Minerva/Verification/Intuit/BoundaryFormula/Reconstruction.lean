import Minerva.Verification.Intuit.BoundaryFormula.Buffer
import Minerva.Verification.Intuit.BoundaryFormula.Geometry

/-! Captured reconstruction writes retain their exact positional circuit. -/

namespace Minerva.Verification.Intuit.BoundaryFormula.Reconstruction

open Aeneas Aeneas.Std Result ControlFlow WP intuit
open MinervaOrder.Intuitionistic.Finite

theorem padding (gates : List Gate) (base : Std.Usize) (filler : formula.Node)
    (storage : Slice formula.Node) (dims : dense.boundary.Dims)
    (positive : 0 < dims.chain.val) (room : base.val + dims.chain.val ≤ storage.val.length)
    (cells : ∀ i, i < dims.chain.val - 1 →
      gates.getD (base.val + i) .bot = decode filler) :
    ∃ after, dense.boundary.write_padding base filler storage dims = ok after ∧
      Filled gates storage after base.val (base.val + (dims.chain.val - 1)) := by
  let inv := fun state : Slice formula.Node × Std.Usize =>
    state.2.val ≤ dims.chain.val - 1 ∧
      Filled gates storage state.1 base.val (base.val + state.2.val)
  unfold dense.boundary.write_padding dense.boundary.write_padding_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => dims.chain.val - 1 - state.2.val)
  · rintro ⟨current, slot⟩ ⟨bounded, filled⟩
    change slot.val ≤ dims.chain.val - 1 at bounded
    change Filled gates storage current base.val (base.val + slot.val) at filled
    change dense.boundary.write_padding_loop.body base filler dims current slot ⦃ _ ⦄
    obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := slot) (y := 1#usize) (by have := dims.chain.hBounds; scalar_tac))
    have step : next.val = slot.val + 1 := by simpa using nextValue
    rw [dense.boundary.write_padding_loop.body, nextRun]
    simp only [bind_tc_ok]
    by_cases more : next.val < dims.chain.val
    · have inside : next < dims.chain := more
      simp only [inside, ite_true]
      obtain ⟨index, indexRun, indexValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := base) (y := slot) (by
          have := Slice.length_ineq storage
          omega))
      have position : index.val = base.val + slot.val := indexValue
      obtain ⟨after, writeRun, written⟩ := filled.update (by omega) index position
        (by rw [filled.length]; omega) filler ((cells slot.val (by omega)).symm)
      rw [indexRun]
      simp only [bind_tc_ok, writeRun, spec_ok]
      change (next.val ≤ dims.chain.val - 1 ∧
        Filled gates storage after base.val (base.val + next.val)) ∧
          dims.chain.val - 1 - next.val < dims.chain.val - 1 - slot.val
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      convert written using 1
      omega
    · have outside : ¬next < dims.chain := more
      have last : slot.val = dims.chain.val - 1 := by omega
      simp only [outside, ite_false, spec_ok]
      exact last ▸ filled
  · exact ⟨by simp, Filled.empty ..⟩

def valueAt (dims : dense.boundary.Dims) (node world : Nat) : Nat :=
  2 + (node * dims.worlds.val + world) * dims.chain.val + dims.worlds.val * 4

def valueGate (subject : frontier.FrontierQuery) (world pending ordinal : Nat)
    (entry : formula.Node) (dims : dense.boundary.Dims) : Gate :=
  match entry with
  | .Atom atom => if Intuit.Model.value subject.query.model world atom.val then .top else .bot
  | .Bottom => .bot
  | .Top => .top
  | .And left right => .and (valueAt dims left.val world) (valueAt dims right.val world)
  | .Or left right => .or (valueAt dims left.val world) (valueAt dims right.val world)
  | .Imp _ _ => .atom (pending * dims.implications.val + ordinal)

theorem value_gate (subject : frontier.FrontierQuery) (world pending ordinal : Std.Usize)
    (entry : formula.Node) (dims : dense.boundary.Dims)
    (modelShape : subject.query.model.values.val.length =
      subject.query.model.frame.worlds.val * subject.query.model.atoms.val)
    (modelWorld : world.val < subject.query.model.frame.worlds.val)
    (valid : Intuit.Formula.NodeValid subject.query.model.atoms.val dims.nodes.val entry)
    (worldBound : world.val < dims.worlds.val)
    (chain : dims.chain.val = BoundaryCircuit.chainSize dims.worlds.val)
    (region : 2 + BoundaryCircuit.reconSize dims.worlds.val dims.nodes.val ≤ dims.final_base.val)
    (bounded : dims.final_base.val + 8 ≤ Usize.max)
    (bitBound : pending.val * dims.implications.val + ordinal.val ≤ Usize.max) :
    ∃ result, dense.boundary.value_gate subject world pending ordinal entry dims = ok result ∧
      decode result = valueGate subject world.val pending.val ordinal.val entry dims := by
  rw [dense.boundary.value_gate.eq_def]
  cases entry with
  | Atom atom =>
    simp only [frontier.FrontierQuery.impl.query, query.Query.impl.model, bind_tc_ok]
    rw [Intuit.atom_value subject.query.model world atom modelShape modelWorld valid]
    simp only [bind_tc_ok]
    change ∃ result, (if Intuit.Model.value subject.query.model world.val atom.val then
      ok formula.Node.Top else ok formula.Node.Bottom) = ok result ∧
        decode result = valueGate subject world.val pending.val ordinal.val (.Atom atom) dims
    cases observed : Intuit.Model.value subject.query.model world.val atom.val with
    | false => exact ⟨.Bottom, rfl, by simp only [decode, valueGate, observed, Bool.false_eq_true, ite_false]⟩
    | true => exact ⟨.Top, rfl, by simp only [decode, valueGate, observed, ite_true]⟩
  | Bottom => exact ⟨.Bottom, rfl, rfl⟩
  | Top => exact ⟨.Top, rfl, rfl⟩
  | And left right =>
    obtain ⟨a, aRun, aValue⟩ := value_position dims chain region bounded left world valid.1 worldBound
    obtain ⟨b, bRun, bValue⟩ := value_position dims chain region bounded right world valid.2 worldBound
    exact ⟨.And a b, by simp only [aRun, bRun, bind_tc_ok], by simp only [decode, valueGate, valueAt, aValue, bValue]⟩
  | Or left right =>
    obtain ⟨a, aRun, aValue⟩ := value_position dims chain region bounded left world valid.1 worldBound
    obtain ⟨b, bRun, bValue⟩ := value_position dims chain region bounded right world valid.2 worldBound
    exact ⟨.Or a b, by simp only [aRun, bRun, bind_tc_ok], by simp only [decode, valueGate, valueAt, aValue, bValue]⟩
  | Imp left right =>
    obtain ⟨product, productRun, productValue⟩ := spec_imp_exists
      (Std.Usize.mul_spec (x := pending) (y := dims.implications) (by omega))
    obtain ⟨index, indexRun, indexValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := product) (y := ordinal) (by omega))
    exact ⟨.Atom index, by simp only [productRun, indexRun, bind_tc_ok], by simp only [decode, valueGate, indexValue, productValue]⟩

def pendingAt (subject : frontier.FrontierQuery) (world : Nat) : Nat :=
  (subject.observation.reachability.rows.prefixes.val.take world).countP Intuit.Dense.isPending

def ordinalAt (subject : frontier.FrontierQuery) (node : Nat) : Nat :=
  (subject.query.formula.nodes.val.take node).countP Intuit.Dense.isImplication

def chainGate (subject : frontier.FrontierQuery) (dims : dense.boundary.Dims)
    (world ordinal left right base future offset : Nat) : Gate :=
  if offset = 0 then
    if Intuit.Frame.access subject.query.model.frame world future then
      .imp (valueAt dims left future) (valueAt dims right future) else .top
  else if offset = 1 then
    if Intuit.Frame.access subject.query.model.frame world future &&
        !(Intuit.Rows.header subject.observation.reachability.rows future).exhausted then
      .atom (pendingAt subject future * dims.implications.val + ordinal) else .top
  else if offset = 2 then .and (base + future * 4) (base + 1 + future * 4)
  else .and (base + 3 + future * 4) (base + 2 + future * 4)

theorem valueAt_position {subject : frontier.FrontierQuery} {checked : Intuit.Frontier.Query.Valid subject}
    {listed : List (Profile subject checked)} {dims : dense.boundary.Dims}
    (shape : Shape subject checked listed dims)
    (node : Fin subject.query.formula.nodes.val.length)
    (world : Fin subject.observation.reachability.frame.worlds.val) :
    valueAt dims node.val world.val =
      BoundaryCircuit.valuePos subject.observation.reachability.frame.worlds.val node world := by
  simp only [valueAt, shape.chain, shape.worlds, BoundaryCircuit.valuePos, BoundaryCircuit.reconBase]

theorem atom_index {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (node : Fin subject.query.formula.nodes.val.length) (left right : Std.Usize)
    (raw : subject.query.formula.nodes.val.getD node.val .Bottom = .Imp left right)
    (world : Fin subject.observation.reachability.frame.worlds.val)
    (pending : (Intuit.Rows.header subject.observation.reachability.rows world.val).exhausted = false) :
    BoundaryCircuit.atomIndex (Intuit.Presentation.semantic checked.observation) (Code subject checked) world node =
      pendingAt subject world.val * (Code subject checked).impCount + ordinalAt subject node.val := by
  have closed : ((Intuit.Presentation.semantic checked.observation).rows world).closed = false :=
    (Intuit.Presentation.semantic_closed checked.observation world).trans pending
  rw [BoundaryCircuit.atomIndex, node_ordinal checked node left right raw,
    pending_ordinal checked ⟨world, closed⟩]
  simp only [pendingAt, ordinalAt]
  ring

theorem chain_cell {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile subject checked))
    (dims : dense.boundary.Dims) (shape : Shape subject checked listed dims)
    (node : Fin subject.query.formula.nodes.val.length) (world future : Fin subject.observation.reachability.frame.worlds.val)
    (left right : Std.Usize)
    (raw : subject.query.formula.nodes.val.getD node.val .Bottom = .Imp left right)
    (exhausted : (Intuit.Rows.header subject.observation.reachability.rows world.val).exhausted = true)
    (offset : Fin 4) :
    (circuit subject checked claim listed).getD
      (BoundaryCircuit.reconBase subject.observation.reachability.frame.worlds.val node world +
        1 + future.val * 4 + offset.val) .bot =
      chainGate subject dims world.val (ordinalAt subject node.val) left.val right.val
        (BoundaryCircuit.reconBase subject.observation.reachability.frame.worlds.val node world)
        future.val offset.val := by
  let valid := (Intuit.Frontier.Check.subject subject checked).nodes
  have instruction := program_instruction subject.query.formula.nodes valid _ le_rfl node
  rw [List.getD_eq_getElem (hn := node.isLt)] at raw
  obtain ⟨a, b, entry, aValue, bValue⟩ := instruction_imp
    subject.query.formula.nodes.val[node.val] (valid node) left right raw
  rw [entry] at instruction
  change (Code subject checked).instruction node = .imp a b at instruction
  have closed := (Intuit.Presentation.semantic_closed checked.observation world).trans exhausted
  have atGate := circuit_at checked claim listed (.inr (.inl (node, (world, .inr (future, offset)))))
  rw [BoundaryCircuit.pos_recon] at atGate
  have position : BoundaryCircuit.chainPos (.inr (future, offset)) = 1 + future.val * 4 + offset.val := by
    simp only [BoundaryCircuit.chainPos]
    omega
  rw [position] at atGate
  rw [show BoundaryCircuit.reconBase subject.observation.reachability.frame.worlds.val node world +
    (1 + future.val * 4 + offset.val) =
      BoundaryCircuit.reconBase subject.observation.reachability.frame.worlds.val node world +
        1 + future.val * 4 + offset.val by omega] at atGate
  rw [atGate]
  simp only [BoundaryCircuit.gate, BoundaryCircuit.reconGate, instruction, closed, ite_true,
    BoundaryCircuit.chainGate, chainGate]
  rw [checked.model]
  simp only [Intuit.Frame.semantic]
  by_cases zero : offset.val = 0
  · simp only [zero, ite_true]
    split
    · rw [←valueAt_position shape, ←valueAt_position shape]
      simp only [Fin.val_castLE, aValue, bValue]
    · rfl
  · simp only [zero, ite_false]
    by_cases one : offset.val = 1
    · simp only [one, ite_true]
      rw [Intuit.Presentation.semantic_closed]
      split
      · have pending : (Intuit.Rows.header subject.observation.reachability.rows future.val).exhausted = false := by
          rename_i matched
          cases headerValue : (Intuit.Rows.header subject.observation.reachability.rows future.val).exhausted
          · rfl
          · simp only [headerValue, Bool.not_true, Bool.and_false, Bool.false_eq_true] at matched
        have index := atom_index checked node left right
          (by rw [List.getD_eq_getElem (hn := node.isLt)]; exact raw) future pending
        rw [←shape.implications] at index
        exact congrArg Gate.atom index
      · rfl
    · simp only [one, ite_false]
      by_cases two : offset.val = 2
      · simp only [two, ite_true, BoundaryCircuit.chainPos]
        congr 1
        all_goals omega
      · simp only [two, ite_false, BoundaryCircuit.chainPos]
        congr 1
        all_goals omega


theorem pending_step (subject : frontier.FrontierQuery) (world : Nat)
    (inside : world < subject.observation.reachability.rows.prefixes.val.length) :
    pendingAt subject (world + 1) = pendingAt subject world +
      if Intuit.Dense.isPending (Intuit.Rows.header subject.observation.reachability.rows world) then 1 else 0 := by
  simp only [pendingAt, List.take_succ_eq_append_getElem inside, List.countP_append,
    List.countP_singleton, Intuit.Rows.header, List.getD_eq_getElem (hn := inside)]

def chainOperand (dims : dense.boundary.Dims) (reach : Bool) (left right future : Nat) : Gate :=
  if reach then .imp (valueAt dims left future) (valueAt dims right future) else .top

theorem chain_operand (dims : dense.boundary.Dims) (left right future : Std.Usize) (reach : Bool)
    (chain : dims.chain.val = BoundaryCircuit.chainSize dims.worlds.val)
    (region : 2 + BoundaryCircuit.reconSize dims.worlds.val dims.nodes.val ≤ dims.final_base.val)
    (bounded : dims.final_base.val + 8 ≤ Usize.max)
    (leftBound : left.val < dims.nodes.val) (rightBound : right.val < dims.nodes.val)
    (futureBound : future.val < dims.worlds.val) :
    ∃ node, (if reach then do
        let a ← dense.boundary.Dims.value dims left future
        let b ← dense.boundary.Dims.value dims right future
        ok (formula.Node.Imp a b)
      else ok formula.Node.Top) = ok node ∧
      decode node = chainOperand dims reach left.val right.val future.val := by
  cases reach with
  | false => exact ⟨.Top, rfl, rfl⟩
  | true =>
    obtain ⟨a, aRun, aValue⟩ := value_position dims chain region bounded left future leftBound futureBound
    obtain ⟨b, bRun, bValue⟩ := value_position dims chain region bounded right future rightBound futureBound
    exact ⟨.Imp a b, by simp only [ite_true, aRun, bRun, bind_tc_ok],
      by simp only [decode, chainOperand, ite_true, valueAt, aValue, bValue]⟩

theorem chain_bit (dims : dense.boundary.Dims) (ordinal pending : Std.Usize)
    (reach : Bool) (header : rows.RowPrefix)
    (bounded : pending.val * dims.implications.val + ordinal.val ≤ Usize.max) :
    ∃ node, (if reach then
        if header.exhausted then ok (true, formula.Node.Top)
        else do
          let product ← pending * dims.implications
          let index ← product + ordinal
          ok (false, formula.Node.Atom index)
      else ok (header.exhausted, formula.Node.Top)) = ok (header.exhausted, node) ∧
      decode node = if reach && !header.exhausted then
        .atom (pending.val * dims.implications.val + ordinal.val) else .top := by
  cases reach with
  | false => exact ⟨.Top, rfl, rfl⟩
  | true =>
    cases exhausted : header.exhausted with
    | true => exact ⟨.Top, rfl, rfl⟩
    | false =>
      obtain ⟨product, productRun, productValue⟩ := spec_imp_exists
        (Std.Usize.mul_spec (x := pending) (y := dims.implications) (by omega))
      obtain ⟨index, indexRun, indexValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := product) (y := ordinal) (by omega))
      exact ⟨.Atom index, by simp only [ite_true, Bool.false_eq_true, ite_false,
        productRun, indexRun, bind_tc_ok], by simp only [decode, Bool.not_false,
          Bool.true_and, ite_true, indexValue, productValue]⟩

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem chain (gates : List Gate) (subject : frontier.FrontierQuery)
    (world ordinal left right base : Std.Usize) (storage : Slice formula.Node) (dims : dense.boundary.Dims)
    (worlds : subject.query.model.frame.worlds = dims.worlds)
    (headers : subject.observation.reachability.rows.prefixes.val.length = dims.worlds.val)
    (frameShape : subject.query.model.frame.access.val.length =
      subject.query.model.frame.worlds.val * subject.query.model.frame.worlds.val)
    (worldBound : world.val < dims.worlds.val)
    (ordinalBound : ordinal.val < dims.implications.val)
    (leftBound : left.val < dims.nodes.val) (rightBound : right.val < dims.nodes.val)
    (chainSize : dims.chain.val = BoundaryCircuit.chainSize dims.worlds.val)
    (region : 2 + BoundaryCircuit.reconSize dims.worlds.val dims.nodes.val ≤ dims.final_base.val)
    (bounded : dims.final_base.val + 8 ≤ Usize.max)
    (bits : dims.worlds.val * dims.implications.val ≤ Usize.max)
    (room : base.val + dims.chain.val ≤ storage.val.length)
    (cells : ∀ future offset, future < dims.worlds.val → offset < 4 →
      gates.getD (base.val + 1 + future * 4 + offset) .bot =
        chainGate subject dims world.val ordinal.val left.val right.val base.val future offset) :
    ∃ after, dense.boundary.write_chain subject world ordinal left right base storage dims = ok after ∧
      Filled gates storage after (base.val + 1) (base.val + dims.chain.val) := by
  have chainValue : dims.chain.val = 1 + dims.worlds.val * 4 := chainSize
  have nativeRoom := Slice.length_ineq storage
  let inv := fun state : Slice formula.Node × Std.Usize × Std.Usize =>
    state.2.2.val ≤ dims.worlds.val ∧
      state.2.1.val = pendingAt subject state.2.2.val ∧
      Filled gates storage state.1 (base.val + 1) (base.val + 1 + state.2.2.val * 4)
  unfold dense.boundary.write_chain
  simp only [frontier.FrontierQuery.impl.query, query.Query.impl.model, model.Model.impl.frame,
    frontier.FrontierQuery.impl.observation, presentation.Presentation.impl.reachability,
    reachability.Reachability.impl.rows, rows.Rows.impl.prefixes, bind_tc_ok]
  unfold dense.boundary.write_chain_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => dims.worlds.val - state.2.2.val)
  · rintro ⟨current, pending, future⟩ ⟨futureLe, pendingEq, filled⟩
    change future.val ≤ dims.worlds.val at futureLe
    change pending.val = pendingAt subject future.val at pendingEq
    change Filled gates storage current (base.val + 1) (base.val + 1 + future.val * 4) at filled
    change dense.boundary.write_chain_loop.body world ordinal left right base dims
      subject.query.model.frame.worlds subject.query.model.frame.access
      subject.observation.reachability.rows.prefixes current pending future ⦃ _ ⦄
    rw [dense.boundary.write_chain_loop.body]
    by_cases more : future.val < dims.worlds.val
    · have inside : future < dims.worlds := more
      simp only [inside, ite_true]
      have pendingLe : pending.val ≤ future.val := by
        rw [pendingEq, pendingAt]
        exact le_trans List.countP_le_length (List.length_take_le ..)
      have bitBound : pending.val * dims.implications.val + ordinal.val ≤ Usize.max := by
        have first := Nat.mul_le_mul_right dims.implications.val (show pending.val + 1 ≤ dims.worlds.val from by omega)
        rw [Nat.add_mul, Nat.one_mul] at first
        omega
      obtain ⟨one, oneRun, oneValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := base) (y := 1#usize) (by scalar_tac))
      obtain ⟨four, fourRun, fourValue⟩ := spec_imp_exists
        (Std.Usize.mul_spec (x := future) (y := 4#usize) (by scalar_tac))
      have fourEq : four.val = future.val * 4 := by simpa using fourValue
      obtain ⟨slot, slotRun, slotValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := one) (y := four) (by scalar_tac))
      have slotEq : slot.val = base.val + 1 + future.val * 4 := by scalar_tac
      rw [oneRun]
      simp only [bind_tc_ok]
      rw [fourRun]
      simp only [bind_tc_ok]
      rw [slotRun]
      simp only [bind_tc_ok, Intuit.slice_index subject.observation.reachability.rows.prefixes future
        ⟨0#usize, false⟩ (by omega)]
      rw [Intuit.relates subject.query.model.frame world future frameShape
        (by simpa only [worlds] using worldBound) (by simpa only [worlds] using more)]
      simp only [bind_tc_ok]
      let header := Intuit.Rows.header subject.observation.reachability.rows future.val
      let reach := Intuit.Frame.access subject.query.model.frame world.val future.val
      obtain ⟨operand, operandRun, operandGate⟩ := chain_operand dims left right future reach
        chainSize region bounded leftBound rightBound more
      change _ = _ at operandRun
      rw [operandRun]
      simp only [bind_tc_ok]
      obtain ⟨first, firstRun, firstWritten⟩ := filled.update (by omega) slot slotEq
        (by rw [filled.length]; omega) operand (by
          rw [operandGate]
          simpa only [chainOperand, chainGate, Nat.reduceEqDiff, ite_true, Nat.add_zero]
            using (cells future.val 0 more (by omega)).symm)
      rw [firstRun]
      simp only [bind_tc_ok]
      obtain ⟨bit, bitRun, bitGate⟩ := chain_bit dims ordinal pending reach header bitBound
      rw [bitRun]
      simp only [bind_tc_ok]
      change (do
        let secondIndex ← slot + 1#usize
        let second ← Slice.update first secondIndex bit
        let previous ← base + four
        let thirdIndex ← slot + 2#usize
        let third ← Slice.update second thirdIndex (.And previous slot)
        let lastIndex ← slot + 3#usize
        let last ← Slice.update third lastIndex (.And thirdIndex secondIndex)
        let nextPending ← if header.exhausted then ok pending else pending + 1#usize
        let next ← future + 1#usize
        ok (cont (last, nextPending, next))) ⦃ _ ⦄
      obtain ⟨secondIndex, secondIndexRun, secondIndexValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := slot) (y := 1#usize) (by scalar_tac))
      have secondEq : secondIndex.val = slot.val + 1 := by simpa using secondIndexValue
      obtain ⟨second, secondRun, secondWritten⟩ := firstWritten.update (by omega) secondIndex
        (by omega) (by rw [firstWritten.length]; omega) bit (by
          rw [bitGate, cells future.val 1 more (by omega)]
          simp only [chainGate, Nat.one_ne_zero, ite_false, ite_true, pendingEq, reach, header])
      rw [secondIndexRun]
      simp only [bind_tc_ok, secondRun]
      obtain ⟨previous, previousRun, previousValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := base) (y := four) (by scalar_tac))
      obtain ⟨thirdIndex, thirdIndexRun, thirdIndexValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := slot) (y := 2#usize) (by scalar_tac))
      have thirdEq : thirdIndex.val = slot.val + 2 := by simpa using thirdIndexValue
      obtain ⟨third, thirdRun, thirdWritten⟩ := secondWritten.update (by omega) thirdIndex
        (by omega) (by rw [secondWritten.length]; omega) (.And previous slot) (by
          rw [cells future.val 2 more (by omega)]
          simp only [decode, chainGate, Nat.reduceEqDiff, ite_false, ite_true,
            previousValue, fourEq, slotEq])
      rw [previousRun, thirdIndexRun]
      simp only [bind_tc_ok, thirdRun]
      obtain ⟨lastIndex, lastIndexRun, lastIndexValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := slot) (y := 3#usize) (by scalar_tac))
      have lastEq : lastIndex.val = slot.val + 3 := by simpa using lastIndexValue
      obtain ⟨last, lastRun, lastWritten⟩ := thirdWritten.update (by omega) lastIndex
        (by omega) (by rw [thirdWritten.length]; omega) (.And thirdIndex secondIndex) (by
          rw [cells future.val 3 more (by omega)]
          simp only [decode, chainGate, Nat.reduceEqDiff, ite_false, thirdEq, secondEq, slotEq]
          congr 1 <;> omega)
      rw [lastIndexRun]
      simp only [bind_tc_ok, lastRun]
      obtain ⟨nextPending, pendingRun, pendingValue⟩ := Intuit.Dense.pending_increment header pending
        (by have := dims.worlds.hBounds; omega)
      obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := future) (y := 1#usize) (by have := dims.worlds.hBounds; scalar_tac))
      have nextEq : next.val = future.val + 1 := by simpa using nextValue
      rw [pendingRun, nextRun]
      simp only [bind_tc_ok, spec_ok]
      change (next.val ≤ dims.worlds.val ∧ nextPending.val = pendingAt subject next.val ∧
        Filled gates storage last (base.val + 1) (base.val + 1 + next.val * 4)) ∧
          dims.worlds.val - next.val < dims.worlds.val - future.val
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [nextEq, pending_step subject future.val (by omega)]
        exact pendingValue.trans (by rw [pendingEq])
      · convert lastWritten using 1
        omega
    · have outside : ¬future < dims.worlds := more
      have last : future.val = dims.worlds.val := by omega
      simp only [outside, ite_false, spec_ok]
      convert filled using 1
      omega
  · exact ⟨by simp, by simp [pendingAt], Filled.empty ..⟩


set_option maxHeartbeats 500000 in
set_option linter.unusedSimpArgs false in
theorem plain_cell {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile subject checked))
    (dims : dense.boundary.Dims) (shape : Shape subject checked listed dims)
    (node : Fin subject.query.formula.nodes.val.length)
    (world : Fin subject.observation.reachability.frame.worlds.val)
    (position : Nat) (inside : position < dims.chain.val)
    (unchained : Intuit.Dense.isImplication (subject.query.formula.nodes.val.getD node.val .Bottom) = false ∨
      (Intuit.Rows.header subject.observation.reachability.rows world.val).exhausted = false) :
    (circuit subject checked claim listed).getD
      (BoundaryCircuit.reconBase subject.observation.reachability.frame.worlds.val node world + position) .bot =
      if position + 1 = dims.chain.val then
        valueGate subject world.val (pendingAt subject world.val) (ordinalAt subject node.val)
          (subject.query.formula.nodes.val.getD node.val .Bottom) dims
      else .top := by
  let slot := (BoundaryCircuit.chainEquiv subject.observation.reachability.frame.worlds.val).symm
    ⟨position, by rw [←shape.worlds, ←shape.chain]; exact inside⟩
  have slotPosition : BoundaryCircuit.chainPos slot = position := by
    rw [←BoundaryCircuit.chainEquiv_val]
    exact congrArg Fin.val ((BoundaryCircuit.chainEquiv subject.observation.reachability.frame.worlds.val).apply_symm_apply
      ⟨position, by rw [←shape.worlds, ←shape.chain]; exact inside⟩)
  have atGate := circuit_at checked claim listed (.inr (.inl (node, (world, slot))))
  rw [BoundaryCircuit.pos_recon, slotPosition] at atGate
  rw [atGate]
  simp only [BoundaryCircuit.gate]
  let valid := (Intuit.Frontier.Check.subject subject checked).nodes
  let entry := subject.query.formula.nodes.val.getD node.val .Bottom
  have validEntry : Intuit.Formula.NodeValid subject.observation.atoms.val node.val entry := by
    simpa only [entry, List.getD_eq_getElem (hn := node.isLt)] using valid node
  have original := program_instruction subject.query.formula.nodes valid _ le_rfl node
  have instruction := original.trans (instruction_congr subject.query.formula.nodes.val[node.val] entry
    (valid node) validEntry (List.getD_eq_getElem subject.query.formula.nodes.val .Bottom node.isLt).symm)
  change (Code subject checked).instruction node = Intuit.Formula.instruction entry validEntry at instruction
  have final : (BoundaryCircuit.chainPos slot = subject.observation.reachability.frame.worlds.val * 4) ↔
      position + 1 = dims.chain.val := by
    rw [slotPosition, shape.chain, shape.worlds]
    simp only [BoundaryCircuit.chainSize]
    omega
  change BoundaryCircuit.reconGate (Intuit.Presentation.semantic checked.observation)
    (Intuit.Model.semantic (Intuit.Presentation.rawModel subject.observation) checked.observation.model)
    (Code subject checked) node world slot =
      if position + 1 = dims.chain.val then valueGate subject world.val (pendingAt subject world.val)
        (ordinalAt subject node.val) entry dims else .top
  cases raw : entry with
  | Atom atom =>
    obtain ⟨a, typed, aValue⟩ := instruction_atom entry validEntry atom raw
    rw [typed] at instruction
    simp only [BoundaryCircuit.reconGate, instruction, final, valueGate, raw]
    by_cases last : position + 1 = dims.chain.val
    · simp only [last, ite_true]
      congr 1
      rw [checked.model]
      simp only [Intuit.Model.semantic, Intuit.Model.value, aValue]
    · simp only [last, ite_false]
  | Bottom =>
    have typed := instruction_bottom entry validEntry raw
    rw [typed] at instruction
    simp only [BoundaryCircuit.reconGate, instruction, final, valueGate, raw]
  | Top =>
    have typed := instruction_top entry validEntry raw
    rw [typed] at instruction
    simp only [BoundaryCircuit.reconGate, instruction, valueGate, raw, ite_self]
  | And left right =>
    obtain ⟨a, b, typed, aValue, bValue⟩ := instruction_and entry validEntry left right raw
    rw [typed] at instruction
    simp only [BoundaryCircuit.reconGate, instruction, final, valueGate, raw]
    by_cases last : position + 1 = dims.chain.val
    · simp only [last, ite_true]
      rw [←valueAt_position shape, ←valueAt_position shape]
      simp only [Fin.val_castLE, aValue, bValue]
    · simp only [last, ite_false]
  | Or left right =>
    obtain ⟨a, b, typed, aValue, bValue⟩ := instruction_or entry validEntry left right raw
    rw [typed] at instruction
    simp only [BoundaryCircuit.reconGate, instruction, final, valueGate, raw]
    by_cases last : position + 1 = dims.chain.val
    · simp only [last, ite_true]
      rw [←valueAt_position shape, ←valueAt_position shape]
      simp only [Fin.val_castLE, aValue, bValue]
    · simp only [last, ite_false]
  | Imp left right =>
    have pending : (Intuit.Rows.header subject.observation.reachability.rows world.val).exhausted = false := by
      rcases unchained with notImp | pending
      · change Intuit.Dense.isImplication entry = false at notImp
        simp only [raw, Intuit.Dense.isImplication, Bool.true_eq_false] at notImp
      · exact pending
    obtain ⟨a, b, typed, _, _⟩ := instruction_imp entry validEntry left right raw
    rw [typed] at instruction
    have closed := (Intuit.Presentation.semantic_closed checked.observation world).trans pending
    simp only [BoundaryCircuit.reconGate, instruction, closed, Bool.false_eq_true, ite_false,
      final, valueGate, raw]
    by_cases last : position + 1 = dims.chain.val
    · simp only [last, ite_true]
      have index := atom_index checked node left right raw world pending
      rw [←shape.implications] at index
      exact congrArg Gate.atom index
    · simp only [last, ite_false]

theorem chain_seed {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile subject checked))
    (node : Fin subject.query.formula.nodes.val.length)
    (world : Fin subject.observation.reachability.frame.worlds.val)
    (left right : Std.Usize)
    (raw : subject.query.formula.nodes.val.getD node.val .Bottom = .Imp left right)
    (exhausted : (Intuit.Rows.header subject.observation.reachability.rows world.val).exhausted = true) :
    (circuit subject checked claim listed).getD
      (BoundaryCircuit.reconBase subject.observation.reachability.frame.worlds.val node world) .bot = .top := by
  let valid := (Intuit.Frontier.Check.subject subject checked).nodes
  have instruction := program_instruction subject.query.formula.nodes valid _ le_rfl node
  obtain ⟨a, b, typed, _, _⟩ := instruction_imp (subject.query.formula.nodes.val[node.val])
    (valid node) left right (by simpa only [List.getD_eq_getElem (hn := node.isLt)] using raw)
  rw [typed] at instruction
  change (Code subject checked).instruction node = .imp a b at instruction
  have closed := (Intuit.Presentation.semantic_closed checked.observation world).trans exhausted
  have atGate := circuit_at checked claim listed (.inr (.inl (node, (world, .inl 0))))
  simpa only [BoundaryCircuit.pos_recon, BoundaryCircuit.chainPos, Nat.add_zero,
    BoundaryCircuit.gate, BoundaryCircuit.reconGate, instruction, closed, ite_true,
    BoundaryCircuit.chainGate] using atGate


private def prepare (subject : frontier.FrontierQuery) (world ordinal base : Std.Usize)
    (entry : formula.Node) (storage : Slice formula.Node) (dims : dense.boundary.Dims)
    (header : rows.RowPrefix) : Result (Slice formula.Node × Bool × Bool) :=
  match entry with
  | .Atom _ => ok (storage, header.exhausted, false)
  | .Bottom => ok (storage, header.exhausted, false)
  | .Top => ok (storage, header.exhausted, false)
  | .And _ _ => ok (storage, header.exhausted, false)
  | .Or _ _ => ok (storage, header.exhausted, false)
  | .Imp left right => if header.exhausted then do
      let seeded ← Slice.update storage base .Top
      let chained ← dense.boundary.write_chain subject world ordinal left right base seeded dims
      ok (chained, true, true)
    else ok (storage, false, false)

private def finish (subject : frontier.FrontierQuery) (world pending ordinal base : Std.Usize)
    (entry : formula.Node) (storage : Slice formula.Node) (dims : dense.boundary.Dims)
    (chained : Bool) : Result (Slice formula.Node) :=
  if chained then ok storage else do
    let padded ← dense.boundary.write_padding base .Top storage dims
    let value ← dense.boundary.value_gate subject world pending ordinal entry dims
    let lastEnd ← base + dims.chain
    let last ← lastEnd - 1#usize
    Slice.update padded last value

private theorem node_valid_mono {atoms before after : Nat} (entry : formula.Node)
    (valid : Intuit.Formula.NodeValid atoms before entry) (later : before ≤ after) :
    Intuit.Formula.NodeValid atoms after entry := by
  cases entry <;> simp only [Intuit.Formula.NodeValid] at * <;> omega

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
private theorem block {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile subject checked))
    (dims : dense.boundary.Dims) (shape : Shape subject checked listed dims)
    (node world pending ordinal base : Std.Usize) (entry : formula.Node)
    (storage : Slice formula.Node) (nodeBound : node.val < dims.nodes.val)
    (worldBound : world.val < dims.worlds.val)
    (raw : entry = subject.query.formula.nodes.val.getD node.val .Bottom)
    (pendingEq : pending.val = pendingAt subject world.val)
    (ordinalEq : ordinal.val = ordinalAt subject node.val)
    (baseEq : base.val = 2 + (node.val * dims.worlds.val + world.val) * dims.chain.val)
    (room : base.val + dims.chain.val ≤ storage.val.length)
    (bounded : dims.final_base.val + 8 ≤ Usize.max) :
    ∃ prepared exhausted chained after,
      prepare subject world ordinal base entry storage dims
        (Intuit.Rows.header subject.observation.reachability.rows world.val) =
          ok (prepared, exhausted, chained) ∧
      finish subject world pending ordinal base entry prepared dims chained = ok after ∧
      exhausted = (Intuit.Rows.header subject.observation.reachability.rows world.val).exhausted ∧
      Filled (circuit subject checked claim listed) storage after base.val (base.val + dims.chain.val) := by
  let j : Fin subject.query.formula.nodes.val.length := ⟨node.val, by rw [←shape.nodes]; exact nodeBound⟩
  let w : Fin subject.observation.reachability.frame.worlds.val := ⟨world.val, by rw [←shape.worlds]; exact worldBound⟩
  have position : base.val = BoundaryCircuit.reconBase subject.observation.reachability.frame.worlds.val j w := by
    simpa only [BoundaryCircuit.reconBase, shape.worlds, shape.chain] using baseEq
  have positive : 0 < dims.chain.val := by rw [shape.chain]; simp [BoundaryCircuit.chainSize]
  have modelWorlds : subject.query.model.frame.worlds = dims.worlds := by
    apply UScalar.eq_of_val_eq
    rw [checked.model]
    exact shape.worlds.symm
  have valid : Intuit.Formula.NodeValid subject.query.model.atoms.val dims.nodes.val entry := by
    apply node_valid_mono entry (later := Nat.le_of_lt nodeBound)
    rw [raw, List.getD_eq_getElem (hn := j.isLt)]
    exact checked.query.subject.nodes j
  have modelShape : subject.query.model.values.val.length =
      subject.query.model.frame.worlds.val * subject.query.model.atoms.val := by
    rw [checked.model]
    exact checked.observation.model.2.1
  have frameShape : subject.query.model.frame.access.val.length =
      subject.query.model.frame.worlds.val * subject.query.model.frame.worlds.val := by
    rw [checked.model]
    exact checked.observation.model.1.1
  have region : 2 + BoundaryCircuit.reconSize dims.worlds.val dims.nodes.val ≤ dims.final_base.val := by
    rw [←shape.nonlocal]
    exact shape.reconstruction_le
  have pendingLe : pending.val ≤ world.val := by
    rw [pendingEq, pendingAt]
    exact le_trans List.countP_le_length (List.length_take_le ..)
  have ordinalLe : ordinal.val ≤ dims.implications.val := by
    rw [ordinalEq, ordinalAt, shape.implications]
    rw [Intuit.Dense.formula_count subject.query.formula.nodes
      (Intuit.Frontier.Check.subject subject checked).nodes]
    have total := congrArg (List.countP Intuit.Dense.isImplication)
      (List.take_append_drop node.val subject.query.formula.nodes.val)
    simp only [List.countP_append] at total
    omega
  have bits := shape.implication_product bounded
  have bitBound : pending.val * dims.implications.val + ordinal.val ≤ Usize.max := by
    have scaled := Nat.mul_le_mul_right dims.implications.val
      (show pending.val + 1 ≤ dims.worlds.val from by omega)
    rw [Nat.add_mul, Nat.one_mul] at scaled
    omega
  by_cases closed : ∃ left right, entry = .Imp left right ∧
      (Intuit.Rows.header subject.observation.reachability.rows world.val).exhausted = true
  · obtain ⟨left, right, entryEq, exhausted⟩ := closed
    have rawImp : subject.query.formula.nodes.val.getD j.val .Bottom = .Imp left right := raw.symm.trans entryEq
    obtain ⟨implication, _, _, _, ordinalValue⟩ := raw_implication checked j left right rawImp
    have ordinalBound : ordinal.val < dims.implications.val := by
      rw [ordinalEq, ordinalAt, ←ordinalValue, shape.implications]
      exact (Code subject checked).impEquiv implication |>.isLt
    have operands : left.val < dims.nodes.val ∧ right.val < dims.nodes.val := by
      simpa only [entryEq, Intuit.Formula.NodeValid] using valid
    let empty := Filled.empty (circuit subject checked claim listed) storage base.val
    obtain ⟨seeded, seedRun, seededFilled⟩ := empty.update (by omega) base rfl
      (by omega) .Top (by rw [position]; exact (chain_seed checked claim listed j w left right rawImp exhausted).symm)
    obtain ⟨after, chainRun, chainFilled⟩ := chain (circuit subject checked claim listed) subject
      world ordinal left right base seeded dims modelWorlds
      (by rw [←subject_worlds checked, ←shape.worlds]) frameShape worldBound ordinalBound
      operands.1 operands.2 shape.chain region bounded bits (by rw [seededFilled.length]; exact room) (by
        intro future offset futureBound offsetBound
        have cell := chain_cell checked claim listed dims shape j w
          ⟨future, by rw [←shape.worlds]; exact futureBound⟩ left right rawImp exhausted
          ⟨offset, offsetBound⟩
        simpa only [position, ordinalEq, j, w] using cell)
    refine ⟨after, true, true, after, ?_, rfl, exhausted.symm, ?_⟩
    · simp only [prepare, entryEq, exhausted, ite_true, seedRun, chainRun, bind_tc_ok]
    · exact seededFilled.trans chainFilled (by omega) (by omega)
  · have unchained : Intuit.Dense.isImplication entry = false ∨
        (Intuit.Rows.header subject.observation.reachability.rows world.val).exhausted = false := by
      cases entry with
      | Atom atom => exact Or.inl rfl
      | Bottom => exact Or.inl rfl
      | Top => exact Or.inl rfl
      | And left right => exact Or.inl rfl
      | Or left right => exact Or.inl rfl
      | Imp left right =>
        right
        cases flag : (Intuit.Rows.header subject.observation.reachability.rows world.val).exhausted
        · rfl
        · exact False.elim (closed ⟨left, right, rfl, flag⟩)
    have prepareRun : prepare subject world ordinal base entry storage dims
        (Intuit.Rows.header subject.observation.reachability.rows world.val) =
          ok (storage, (Intuit.Rows.header subject.observation.reachability.rows world.val).exhausted, false) := by
      cases entry <;> simp only [prepare]
      rcases unchained with impossible | flag
      · simp only [Intuit.Dense.isImplication, Bool.true_eq_false] at impossible
      · simp only [flag, Bool.false_eq_true, ite_false]
    obtain ⟨padded, paddingRun, paddedFilled⟩ := padding (circuit subject checked claim listed)
      base .Top storage dims positive room (by
        intro i inside
        have cell := plain_cell checked claim listed dims shape j w i (by omega)
          (by simpa only [raw] using unchained)
        rw [←position, if_neg (by omega)] at cell
        exact cell)
    obtain ⟨value, valueRun, valueGateEq⟩ := value_gate subject world pending ordinal entry dims
      modelShape (by rw [modelWorlds]; exact worldBound) valid worldBound shape.chain region bounded bitBound
    obtain ⟨lastEnd, endRun, endValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := base) (y := dims.chain) (by have := Slice.length_ineq storage; omega))
    obtain ⟨last, lastRun, lastValue⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := lastEnd) (y := 1#usize) (by scalar_tac))
    have lastEq : last.val = base.val + (dims.chain.val - 1) := by scalar_tac
    obtain ⟨after, afterRun, afterFilled⟩ := paddedFilled.update (by omega) last lastEq
      (by rw [paddedFilled.length]; omega) value (by
        rw [valueGateEq]
        have cell := plain_cell checked claim listed dims shape j w (dims.chain.val - 1) (by omega)
          (by simpa only [raw] using unchained)
        rw [←position, if_pos (by omega)] at cell
        simpa only [raw, pendingEq, ordinalEq, j, w] using cell.symm)
    refine ⟨storage, _, false, after, prepareRun, ?_, rfl, ?_⟩
    · simp only [finish, Bool.false_eq_true, ite_false, paddingRun, valueRun, endRun,
        lastRun, afterRun, bind_tc_ok]
    · convert afterFilled using 1
      omega


set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem node_blocks {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile subject checked))
    (storage : Slice formula.Node) (dims : dense.boundary.Dims)
    (shape : Shape subject checked listed dims) (node ordinal : Std.Usize) (entry : formula.Node)
    (nodeBound : node.val < dims.nodes.val)
    (raw : entry = subject.query.formula.nodes.val.getD node.val .Bottom)
    (ordinalEq : ordinal.val = ordinalAt subject node.val)
    (room : dims.final_base.val + 8 ≤ storage.val.length)
    (bounded : dims.final_base.val + 8 ≤ Usize.max) :
    ∃ after, dense.boundary.write_node_blocks subject node ordinal entry storage dims = ok after ∧
      Filled (circuit subject checked claim listed) storage after
        (2 + node.val * dims.worlds.val * dims.chain.val)
        (2 + (node.val + 1) * dims.worlds.val * dims.chain.val) := by
  have chainPositive : 0 < dims.chain.val := by rw [shape.chain]; simp [BoundaryCircuit.chainSize]
  have nodeRegion : 2 + (node.val + 1) * dims.worlds.val * dims.chain.val ≤ dims.nonlocal_base.val := by
    have scaled := Nat.mul_le_mul_right dims.worlds.val nodeBound
    have chains := Nat.mul_le_mul_right dims.chain.val scaled
    rw [shape.nonlocal, BoundaryCircuit.reconSize]
    rw [←shape.chain]
    simpa only [Nat.succ_eq_add_one, Nat.mul_assoc] using Nat.add_le_add_left chains 2
  let start := 2 + node.val * dims.worlds.val * dims.chain.val
  let inv := fun state : Slice formula.Node × Std.Usize × Std.Usize =>
    state.2.2.val ≤ dims.worlds.val ∧
      state.2.1.val = pendingAt subject state.2.2.val ∧
      Filled (circuit subject checked claim listed) storage state.1 start
        (2 + (node.val * dims.worlds.val + state.2.2.val) * dims.chain.val)
  unfold dense.boundary.write_node_blocks
  simp only [frontier.FrontierQuery.impl.observation, presentation.Presentation.impl.reachability,
    reachability.Reachability.impl.rows, rows.Rows.impl.prefixes, bind_tc_ok]
  unfold dense.boundary.write_node_blocks_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => dims.worlds.val - state.2.2.val)
  · rintro ⟨current, pending, world⟩ ⟨worldLe, pendingEq, filled⟩
    change world.val ≤ dims.worlds.val at worldLe
    change pending.val = pendingAt subject world.val at pendingEq
    change Filled (circuit subject checked claim listed) storage current start
      (2 + (node.val * dims.worlds.val + world.val) * dims.chain.val) at filled
    change dense.boundary.write_node_blocks_loop.body
      subject.observation.reachability.rows.prefixes subject.observation.reachability.rows.entries
      subject.observation.reachability.frame.worlds subject.observation.reachability.frame.access
      subject.observation.atoms subject.observation.values subject.query.model.frame.worlds
      subject.query.model.frame.access subject.query.model.atoms subject.query.model.values
      subject.query.formula.atoms subject.query.formula.nodes subject.query.world subject.query.cells
      node ordinal entry dims subject.observation.reachability.rows.prefixes current pending world ⦃ _ ⦄
    rw [dense.boundary.write_node_blocks_loop.body]
    by_cases more : world.val < dims.worlds.val
    · have inside : world < dims.worlds := more
      simp only [inside, ite_true]
      have endBound : 2 + (node.val * dims.worlds.val + world.val + 1) * dims.chain.val ≤
          dims.nonlocal_base.val := by
        have indexBound : node.val * dims.worlds.val + world.val + 1 ≤
            (node.val + 1) * dims.worlds.val := by rw [Nat.add_mul, Nat.one_mul]; omega
        have scaled := Nat.mul_le_mul_right dims.chain.val indexBound
        omega
      rw [Nat.add_mul, Nat.one_mul] at endBound
      have nonlocalLe := shape.reconstruction_le
      have positionLe : node.val * dims.worlds.val + world.val ≤
          (node.val * dims.worlds.val + world.val) * dims.chain.val :=
        Nat.le_mul_of_pos_right _ chainPositive
      obtain ⟨product, productRun, productValue⟩ := spec_imp_exists
        (Std.Usize.mul_spec (x := node) (y := dims.worlds) (by omega))
      obtain ⟨index, indexRun, indexValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := product) (y := world) (by omega))
      obtain ⟨scaled, scaledRun, scaledValue⟩ := spec_imp_exists
        (Std.Usize.mul_spec (x := index) (y := dims.chain) (by rw [indexValue, productValue]; omega))
      obtain ⟨base, baseRun, baseValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := 2#usize) (y := scaled) (by scalar_tac))
      have baseEq : base.val = 2 + (node.val * dims.worlds.val + world.val) * dims.chain.val := by scalar_tac
      rw [productRun]
      simp only [bind_tc_ok]
      rw [indexRun]
      simp only [bind_tc_ok]
      rw [scaledRun]
      simp only [bind_tc_ok]
      rw [baseRun]
      simp only [bind_tc_ok, Intuit.slice_index subject.observation.reachability.rows.prefixes world
        ⟨0#usize, false⟩ (by rw [←subject_worlds checked, ←shape.worlds]; exact more)]
      let header := Intuit.Rows.header subject.observation.reachability.rows world.val
      change (do
        let (prepared, exhausted, chained) ← prepare subject world ordinal base entry current dims header
        let after ← finish subject world pending ordinal base entry prepared dims chained
        let nextPending ← if exhausted then ok pending else pending + 1#usize
        let nextWorld ← world + 1#usize
        ok (cont (after, nextPending, nextWorld))) ⦃ _ ⦄
      obtain ⟨prepared, exhausted, chained, after, prepareRun, finishRun, flag, written⟩ :=
        block checked claim listed dims shape node world pending ordinal base entry current nodeBound more
          raw pendingEq ordinalEq baseEq (by rw [filled.length, baseEq]; omega)
          bounded
      rw [prepareRun]
      simp only [bind_tc_ok]
      change (do
        let last ← finish subject world pending ordinal base entry prepared dims chained
        let nextPending ← if exhausted then ok pending else pending + 1#usize
        let nextWorld ← world + 1#usize
        ok (cont (last, nextPending, nextWorld))) ⦃ _ ⦄
      rw [finishRun]
      simp only [bind_tc_ok, flag]
      have pendingLe : pending.val ≤ world.val := by
        rw [pendingEq, pendingAt]
        exact le_trans List.countP_le_length (List.length_take_le ..)
      obtain ⟨nextPending, pendingRun, pendingValue⟩ := Intuit.Dense.pending_increment header pending
        (by have := dims.worlds.hBounds; omega)
      obtain ⟨nextWorld, worldRun, worldValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := world) (y := 1#usize) (by have := dims.worlds.hBounds; scalar_tac))
      have nextEq : nextWorld.val = world.val + 1 := by simpa using worldValue
      rw [pendingRun, worldRun]
      simp only [bind_tc_ok, spec_ok]
      change (nextWorld.val ≤ dims.worlds.val ∧ nextPending.val = pendingAt subject nextWorld.val ∧
        Filled (circuit subject checked claim listed) storage after start
          (2 + (node.val * dims.worlds.val + nextWorld.val) * dims.chain.val)) ∧
            dims.worlds.val - nextWorld.val < dims.worlds.val - world.val
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [nextEq, pending_step subject world.val (by rw [←subject_worlds checked, ←shape.worlds]; exact more)]
        exact pendingValue.trans (by rw [pendingEq])
      · have composed := filled.trans (by simpa only [baseEq] using written)
          (by dsimp only [start]; rw [Nat.add_mul]; omega) (by omega)
        convert composed using 1
        rw [nextEq]
        ring
    · have outside : ¬world < dims.worlds := more
      have last : world.val = dims.worlds.val := by omega
      simp only [outside, ite_false, spec_ok]
      convert filled using 1
      rw [last]
      ring
  · refine ⟨by simp, by simp [pendingAt], ?_⟩
    simpa [start] using
      Filled.empty (circuit subject checked claim listed) storage start


private theorem ordinal_step (subject : frontier.FrontierQuery) (node : Nat)
    (inside : node < subject.query.formula.nodes.val.length) :
    ordinalAt subject (node + 1) = ordinalAt subject node +
      if Intuit.Dense.isImplication (subject.query.formula.nodes.val.getD node .Bottom) then 1 else 0 := by
  simp only [ordinalAt, List.take_succ_eq_append_getElem inside, List.countP_append,
    List.countP_singleton, List.getD_eq_getElem subject.query.formula.nodes.val .Bottom inside]

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem write {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile subject checked))
    (storage : Slice formula.Node) (dims : dense.boundary.Dims)
    (shape : Shape subject checked listed dims)
    (room : dims.final_base.val + 8 ≤ storage.val.length)
    (bounded : dims.final_base.val + 8 ≤ Usize.max) :
    ∃ after, dense.boundary.write_reconstruction subject storage dims = ok after ∧
      Filled (circuit subject checked claim listed) storage after 2 dims.nonlocal_base.val := by
  let inv := fun state : Slice formula.Node × Std.Usize × Std.Usize =>
    state.2.2.val ≤ dims.nodes.val ∧
      state.2.1.val = ordinalAt subject state.2.2.val ∧
      Filled (circuit subject checked claim listed) storage state.1 2
        (2 + state.2.2.val * dims.worlds.val * dims.chain.val)
  unfold dense.boundary.write_reconstruction
  simp only [frontier.FrontierQuery.impl.query, query.Query.impl.formula, formula.Formula.impl.nodes, bind_tc_ok]
  unfold dense.boundary.write_reconstruction_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => dims.nodes.val - state.2.2.val)
  · rintro ⟨current, ordinal, node⟩ ⟨nodeLe, ordinalEq, filled⟩
    change node.val ≤ dims.nodes.val at nodeLe
    change ordinal.val = ordinalAt subject node.val at ordinalEq
    change Filled (circuit subject checked claim listed) storage current 2
      (2 + node.val * dims.worlds.val * dims.chain.val) at filled
    change dense.boundary.write_reconstruction_loop.body
      subject.observation.reachability.rows.prefixes subject.observation.reachability.rows.entries
      subject.observation.reachability.frame.worlds subject.observation.reachability.frame.access
      subject.observation.atoms subject.observation.values subject.query.model.frame.worlds
      subject.query.model.frame.access subject.query.model.atoms subject.query.model.values
      subject.query.formula.atoms subject.query.formula.nodes subject.query.world subject.query.cells
      dims subject.query.formula.nodes current ordinal node ⦃ _ ⦄
    rw [dense.boundary.write_reconstruction_loop.body]
    by_cases more : node.val < dims.nodes.val
    · have inside : node < dims.nodes := more
      have rawInside : node.val < subject.query.formula.nodes.val.length := by rw [←shape.nodes]; exact more
      simp only [inside, ite_true, Intuit.slice_index subject.query.formula.nodes node .Bottom rawInside, bind_tc_ok]
      obtain ⟨after, afterRun, written⟩ := node_blocks checked claim listed current dims shape node ordinal
        (subject.query.formula.nodes.val.getD node.val .Bottom) more rfl ordinalEq
        (by rw [filled.length]; exact room) bounded
      rw [afterRun]
      simp only [bind_tc_ok]
      have ordinalLe : ordinal.val ≤ node.val := by
        rw [ordinalEq, ordinalAt]
        exact le_trans List.countP_le_length (List.length_take_le ..)
      obtain ⟨nextOrdinal, ordinalRun, ordinalValue⟩ := Intuit.Dense.implication_increment
        (subject.query.formula.nodes.val.getD node.val .Bottom) ordinal
        (by have native := Slice.length_ineq subject.query.formula.nodes; rw [←shape.nodes] at native; omega)
      obtain ⟨nextNode, nodeRun, nodeValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := node) (y := 1#usize) (by have := dims.nodes.hBounds; scalar_tac))
      have nextEq : nextNode.val = node.val + 1 := by simpa using nodeValue
      cases currentEntry : subject.query.formula.nodes.val.getD node.val .Bottom <;>
        simp only [currentEntry] at ordinalRun ⊢
      all_goals
        rw [ordinalRun]
        simp only [bind_tc_ok]
        rw [nodeRun]
        simp only [bind_tc_ok, spec_ok]
        change (nextNode.val ≤ dims.nodes.val ∧ nextOrdinal.val = ordinalAt subject nextNode.val ∧
          Filled (circuit subject checked claim listed) storage after 2
            (2 + nextNode.val * dims.worlds.val * dims.chain.val)) ∧
              dims.nodes.val - nextNode.val < dims.nodes.val - node.val
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [nextEq, ordinal_step subject node.val rawInside]
          exact ordinalValue.trans (by rw [ordinalEq])
        · rw [nextEq]
          exact filled.trans written (by omega) (by
            have scaled := Nat.mul_le_mul_right dims.worlds.val (show node.val ≤ node.val + 1 from by omega)
            have chains := Nat.mul_le_mul_right dims.chain.val scaled
            omega)
    · have outside : ¬node < dims.nodes := more
      have last : node.val = dims.nodes.val := by omega
      simp only [outside, ite_false, spec_ok]
      convert filled using 1
      rw [last, shape.nonlocal, BoundaryCircuit.reconSize, ←shape.chain]
      ring
  · refine ⟨by simp, by simp [ordinalAt], ?_⟩
    simpa using Filled.empty (circuit subject checked claim listed) storage 2

end Minerva.Verification.Intuit.BoundaryFormula.Reconstruction

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.padding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.padding

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.valueAt' does not depend on any axioms
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.valueAt

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.valueGate' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.valueGate

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.value_gate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.value_gate

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.pendingAt' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.pendingAt

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.ordinalAt' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.ordinalAt

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.chainGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.chainGate

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.valueAt_position' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.valueAt_position

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.atom_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.atom_index

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.chain_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.chain_cell

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.pending_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.pending_step

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.chainOperand' does not depend on any axioms
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.chainOperand

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.chain_operand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.chain_operand

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.chain_bit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.chain_bit

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.chain

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.plain_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.plain_cell

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.chain_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.chain_seed

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.node_blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.node_blocks

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Reconstruction.write
