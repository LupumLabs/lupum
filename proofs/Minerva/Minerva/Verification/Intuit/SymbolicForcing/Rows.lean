import Minerva.Verification.Intuit.SymbolicForcing.Predecessors

/-! Stored payloads and equations are checked at every native node and mask. -/

namespace Minerva.Verification.Intuit.SymbolicForcing.Rows

open Aeneas Aeneas.Std Result ControlFlow WP intuit

def PayloadValid (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (position : Nat) : Prop :=
  match candidate.cutoffs.val.getD position .Infinity with
  | .Infinity => True
  | .Finite value => value.val % layout.delta.val = position % layout.delta.val

def PayloadOutcome (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (budget : error.Budget) (result : core.result.Result error.Budget symbolic.error.SymbolicError) : Prop :=
  match result with
  | .Ok remaining => (∀ position, position < layout.cells.val → PayloadValid layout candidate position) ∧
      remaining.remaining.val + layout.cells.val = budget.remaining.val
  | .Err failure => ∃ position, position < layout.cells.val ∧
      (∀ prior, prior < position → PayloadValid layout candidate prior) ∧
      ((failure = .Refused Intuit.workRefusal ∧ budget.remaining.val = position) ∨
        ∃ node mask residue value, failure = .Rejected (.CutoffResidue node mask residue value) ∧
          candidate.cutoffs.val.getD position .Infinity = .Finite value ∧
          node.val = position / layout.delta.val / layout.masks.val ∧
          mask.val = position / layout.delta.val % layout.masks.val ∧
          residue.val = position % layout.delta.val ∧
          value.val % layout.delta.val ≠ residue.val ∧ position + 1 ≤ budget.remaining.val)

theorem payloads {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (budget : error.Budget) :
    ∃ result, symbolic.rows.payloads layout candidate.cutoffs budget = ok result ∧
      PayloadOutcome layout candidate budget result := by
  have deltaNonzero : layout.delta.val ≠ 0 := by have := prepared.deltaPositive; omega
  have masksPositive : 0 < layout.masks.val := by rw [prepared.masksEq]; exact Nat.two_pow_pos _
  have masksNonzero : layout.masks.val ≠ 0 := by omega
  let inv := fun state : error.Budget × Std.Usize => state.2.val ≤ layout.cells.val ∧
    (∀ prior, prior < state.2.val → PayloadValid layout candidate prior) ∧
    state.1.remaining.val + state.2.val = budget.remaining.val
  unfold symbolic.rows.payloads symbolic.rows.payloads_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => layout.cells.val - state.2.val)
  · rintro ⟨current, position⟩ ⟨bound, checked, account⟩
    dsimp at bound checked account ⊢
    rw [symbolic.rows.payloads_loop.body]
    by_cases active : position < layout.cells
    · have positionBound : position.val < layout.cells.val := by scalar_tac
      have inside : position.val < candidate.cutoffs.val.length := by rw [tables.cutoffsLength]; exact positionBound
      simp only [if_pos active]
      obtain ⟨spent, spentRun, spentOutcome⟩ := Intuit.spend current
      rw [spentRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok, spec_ok, PayloadOutcome]
        exact ⟨position.val, positionBound, checked, Or.inl ⟨congrArg _ spentOutcome.1, by omega⟩⟩
      | Ok remaining =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        rw [Intuit.slice_index candidate.cutoffs position .Infinity inside, bind_tc_ok]
        have incrementFits : position.val + 1 ≤ Usize.max := by scalar_tac
        obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
        have nv : next.val = position.val + 1 := by simpa using nextValue
        cases selected : candidate.cutoffs.val.getD position.val .Infinity with
        | Infinity =>
          rw [nextRun]
          simp only [bind_tc_ok, spec_ok]
          dsimp [inv]
          refine ⟨⟨by omega, ?_, by omega⟩, by omega⟩
          intro prior priorBound
          by_cases earlier : prior < position.val
          · exact checked prior earlier
          · have equal : prior = position.val := by omega
            simp only [PayloadValid, equal, selected]
        | Finite value =>
          dsimp only
          obtain ⟨residue, residueRun, residueValue⟩ := spec_imp_exists (Std.Usize.rem_spec position deltaNonzero)
          obtain ⟨valueResidue, valueRun, valueValue⟩ := spec_imp_exists (Std.Usize.rem_spec value deltaNonzero)
          rw [residueRun, bind_tc_ok, valueRun, bind_tc_ok]
          by_cases mismatch : valueResidue != residue
          · simp only [if_pos mismatch]
            obtain ⟨base, baseRun, baseValue⟩ := spec_imp_exists (Std.Usize.div_spec position deltaNonzero)
            obtain ⟨node, nodeRun, nodeValue⟩ := spec_imp_exists (Std.Usize.div_spec base masksNonzero)
            obtain ⟨mask, maskRun, maskValue⟩ := spec_imp_exists (Std.Usize.rem_spec base masksNonzero)
            rw [baseRun, bind_tc_ok, nodeRun, bind_tc_ok, maskRun, bind_tc_ok]
            simp only [spec_ok, PayloadOutcome]
            refine ⟨position.val, positionBound, checked, Or.inr ⟨node, mask, residue, value,
              rfl, selected, ?_, ?_, residueValue, ?_, by omega⟩⟩
            · rw [nodeValue, baseValue]
            · rw [maskValue, baseValue]
            · scalar_tac
          · simp only [if_neg mismatch]
            rw [nextRun]
            simp only [bind_tc_ok, spec_ok]
            dsimp [inv]
            refine ⟨⟨by omega, ?_, by omega⟩, by omega⟩
            intro prior priorBound
            by_cases earlier : prior < position.val
            · exact checked prior earlier
            · have equal : prior = position.val := by omega
              simp only [PayloadValid, equal, selected]
              scalar_tac
    · have reached : position.val = layout.cells.val := by scalar_tac
      simp only [if_neg active, spec_ok, PayloadOutcome]
      exact ⟨fun prior priorBound => checked prior (by omega), by omega⟩
  · simp [inv]

theorem payload_valid {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (checked : ∀ position, position < layout.cells.val → PayloadValid layout candidate position)
    (node : Fin layout.formula.nodes.val.length) :
    (Representation.row prepared tables node).Valid (Representation.menu prepared)
      (Representation.menu_nonempty prepared) := by
  intro atoms residue
  let mask := Encoding.encodeMask atoms
  have maskBound : mask.val < layout.masks.val := by rw [prepared.masksEq]; exact mask.isLt
  have residueBound : residue.val < layout.delta.val := by rw [Representation.delta_eq prepared]; exact residue.isLt
  have masksPositive : 0 < layout.masks.val := by rw [prepared.masksEq]; exact Nat.two_pow_pos _
  have blockBound : node.val * layout.masks.val + mask.val < layout.formula.nodes.val.length * layout.masks.val := by
    have grow := Nat.mul_le_mul_right layout.masks.val (show node.val + 1 ≤ layout.formula.nodes.val.length by omega)
    nlinarith
  have positionBound : (node.val * layout.masks.val + mask.val) * layout.delta.val + residue.val < layout.cells.val := by
    rw [prepared.cellsEq]
    have grow := Nat.mul_le_mul_right layout.delta.val
      (show node.val * layout.masks.val + mask.val + 1 ≤ layout.formula.nodes.val.length * layout.masks.val by omega)
    nlinarith
  have valid := checked _ positionBound
  have residueExact : ((node.val * layout.masks.val + mask.val) * layout.delta.val + residue.val) % layout.delta.val =
      residue.val := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod, Nat.zero_add,
      Nat.mod_mod, Nat.mod_eq_of_lt residueBound]
  change (Arithmetic.decodeCutoff (Representation.cutoff layout candidate node.val mask.val residue.val)).recTopCoe
    True (fun value => value % Minerva.Intuit.SymbolicForcing.Menu.delta (Representation.menu prepared)
      (Representation.menu_nonempty prepared) = residue.val)
  cases selected : Representation.cutoff layout candidate node.val mask.val residue.val with
  | Infinity => trivial
  | Finite value =>
    change value.val % Minerva.Intuit.SymbolicForcing.Menu.delta (Representation.menu prepared)
      (Representation.menu_nonempty prepared) = residue.val
    have congruent : value.val % layout.delta.val = residue.val := by
      have lookupSelected := selected
      unfold Representation.cutoff at lookupSelected
      simpa only [PayloadValid, lookupSelected, residueExact] using valid
    simpa only [Representation.delta_eq prepared] using congruent

def equationValue (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (node mask weight residue : Nat) : WithTop Nat :=
  match layout.formula.nodes.val.getD node .Bottom with
  | .Atom atom => if mask.testBit atom.val then ⊤ else (residue : WithTop Nat)
  | .Bottom => (residue : WithTop Nat)
  | .Top => ⊤
  | .And left right => min
      (Arithmetic.decodeCutoff (Representation.cutoff layout candidate left.val mask residue))
      (Arithmetic.decodeCutoff (Representation.cutoff layout candidate right.val mask residue))
  | .Or left right => max
      (Arithmetic.decodeCutoff (Representation.cutoff layout candidate left.val mask residue))
      (Arithmetic.decodeCutoff (Representation.cutoff layout candidate right.val mask residue))
  | .Imp left right => min
      (Predecessors.neutralPrefix layout candidate left.val right.val mask residue layout.delta.val)
      (Predecessors.acquisitionPrefix layout candidate node mask weight residue layout.weights.val.length)

def equationWork (layout : symbolic.check.Layout) (node : Nat) : Nat :=
  match layout.formula.nodes.val.getD node .Bottom with
  | .Imp _ _ => layout.delta.val + layout.weights.val.length
  | _ => 0

def equationSafe (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (node mask weight residue : Nat) : Prop :=
  match layout.formula.nodes.val.getD node .Bottom with
  | .Imp left right =>
    (∀ seed, seed < layout.delta.val →
      Predecessors.Fits (Predecessors.neutralCandidate layout candidate left.val right.val mask residue seed)) ∧
    (∀ atom, atom < layout.weights.val.length →
      Predecessors.Fits (Predecessors.acquisitionCandidate layout candidate node mask weight residue atom))
  | _ => True

def EquationOutcome (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (node mask weight residue : Std.Usize) (budget : error.Budget)
    (result : core.result.Result (symbolic.SymbolicCutoff × error.Budget) error.Refusal) : Prop :=
  match result with
  | .Ok pair => Arithmetic.decodeCutoff pair.1 = equationValue layout candidate node.val mask.val weight.val residue.val ∧
      equationSafe layout candidate node.val mask.val weight.val residue.val ∧
      pair.2.remaining.val + equationWork layout node.val = budget.remaining.val
  | .Err refusal =>
    match layout.formula.nodes.val.getD node.val .Bottom with
    | .Imp left right => Predecessors.ImpOutcome layout candidate left right node mask weight residue budget (.Err refusal)
    | _ => False

theorem equation {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (node mask weight residue : Std.Usize) (budget : error.Budget)
    (nodeBound : node.val < layout.formula.nodes.val.length) (maskBound : mask.val < layout.masks.val)
    (residueBound : residue.val < layout.delta.val)
    (weightExact : weight.val = Phase.weightPrefix layout.weights mask layout.weights.val.length) :
    ∃ result, symbolic.rows.equation layout candidate node mask weight residue budget = ok result ∧
      EquationOutcome layout candidate node mask weight residue budget result := by
  have instructionValid : Intuit.Formula.NodeValid layout.formula.atoms.val node.val
      (layout.formula.nodes.val.getD node.val .Bottom) := by
    rw [List.getD_eq_getElem _ _ nodeBound]
    exact prepared.formulaValid ⟨node.val, nodeBound⟩
  rw [symbolic.rows.equation, formula.Formula.impl.nodes, bind_tc_ok,
    Intuit.slice_index layout.formula.nodes node .Bottom nodeBound, bind_tc_ok]
  cases selected : layout.formula.nodes.val.getD node.val .Bottom with
  | Atom atom =>
    dsimp only
    have atomBound : atom.val < layout.formula.atoms.val := by
      simpa only [selected, Intuit.Formula.NodeValid] using instructionValid
    rw [Arithmetic.contains mask atom (lt_trans atomBound (Intuit.Dense.Access.power_width _ prepared.masksEq)), bind_tc_ok]
    by_cases present : mask.val.testBit atom.val
    · simp only [if_pos present]
      exact ⟨_, rfl, by simp only [EquationOutcome, equationValue, equationSafe, equationWork, selected,
        if_pos present, Arithmetic.decodeCutoff, Nat.add_zero, and_true]⟩
    · simp only [if_neg present]
      exact ⟨_, rfl, by simp only [EquationOutcome, equationValue, equationSafe, equationWork, selected,
        if_neg present, Arithmetic.decodeCutoff, Nat.add_zero, and_true]⟩
  | Bottom =>
    exact ⟨_, rfl, by simp only [EquationOutcome, equationValue, equationSafe, equationWork, selected,
      Arithmetic.decodeCutoff, Nat.add_zero, and_true]⟩
  | Top =>
    exact ⟨_, rfl, by simp only [EquationOutcome, equationValue, equationSafe, equationWork, selected,
      Arithmetic.decodeCutoff, Nat.add_zero, and_true]⟩
  | And left right =>
    dsimp only
    have operandBounds : left.val < node.val ∧ right.val < node.val := by
      simpa only [selected, Intuit.Formula.NodeValid] using instructionValid
    have leftBound := lt_trans operandBounds.1 nodeBound
    have rightBound := lt_trans operandBounds.2 nodeBound
    obtain ⟨leftPosition, leftRun, leftExact, _⟩ := Access.index prepared left mask residue leftBound maskBound residueBound
    rw [leftRun]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    rw [Access.cutoff_index prepared tables left mask residue leftPosition leftBound maskBound residueBound leftExact,
      bind_tc_ok]
    obtain ⟨rightPosition, rightRun, rightExact, _⟩ := Access.index prepared right mask residue rightBound maskBound residueBound
    rw [rightRun]
    simp only [bind_tc_ok]
    rw [Access.cutoff_index prepared tables right mask residue rightPosition rightBound maskBound residueBound rightExact,
      bind_tc_ok]
    obtain ⟨expected, expectedRun, expectedValue⟩ := Arithmetic.minimum
      (Representation.cutoff layout candidate left.val mask.val residue.val)
      (Representation.cutoff layout candidate right.val mask.val residue.val)
    rw [expectedRun, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [EquationOutcome, equationValue, equationSafe, equationWork, selected]
    exact ⟨expectedValue, trivial, rfl⟩
  | Or left right =>
    dsimp only
    have operandBounds : left.val < node.val ∧ right.val < node.val := by
      simpa only [selected, Intuit.Formula.NodeValid] using instructionValid
    have leftBound := lt_trans operandBounds.1 nodeBound
    have rightBound := lt_trans operandBounds.2 nodeBound
    obtain ⟨leftPosition, leftRun, leftExact, _⟩ := Access.index prepared left mask residue leftBound maskBound residueBound
    rw [leftRun]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    rw [Access.cutoff_index prepared tables left mask residue leftPosition leftBound maskBound residueBound leftExact,
      bind_tc_ok]
    obtain ⟨rightPosition, rightRun, rightExact, _⟩ := Access.index prepared right mask residue rightBound maskBound residueBound
    rw [rightRun]
    simp only [bind_tc_ok]
    rw [Access.cutoff_index prepared tables right mask residue rightPosition rightBound maskBound residueBound rightExact,
      bind_tc_ok]
    obtain ⟨expected, expectedRun, expectedValue⟩ := Arithmetic.maximum
      (Representation.cutoff layout candidate left.val mask.val residue.val)
      (Representation.cutoff layout candidate right.val mask.val residue.val)
    rw [expectedRun, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [EquationOutcome, equationValue, equationSafe, equationWork, selected]
    exact ⟨expectedValue, trivial, rfl⟩
  | Imp left right =>
    have operandBounds : left.val < node.val ∧ right.val < node.val := by
      simpa only [selected, Intuit.Formula.NodeValid] using instructionValid
    obtain ⟨result, run, outcome⟩ := Predecessors.implication prepared tables left right node mask weight residue budget
      (lt_trans operandBounds.1 nodeBound) (lt_trans operandBounds.2 nodeBound)
      nodeBound maskBound residueBound weightExact
    refine ⟨result, run, ?_⟩
    cases result with
    | Err refusal => simpa only [EquationOutcome, selected] using outcome
    | Ok pair =>
      simp only [EquationOutcome, equationValue, equationSafe, equationWork, selected]
      refine ⟨?_, ?_, ?_⟩
      · exact outcome.1
      · exact ⟨outcome.2.1, outcome.2.2.1⟩
      · have account := outcome.2.2.2
        omega

def workPrefix (work : Nat → Nat) (stop : Nat) : Nat :=
  ∑ index ∈ Finset.range stop, work index

theorem workPrefix_zero (work : Nat → Nat) : workPrefix work 0 = 0 := by simp [workPrefix]

theorem workPrefix_succ (work : Nat → Nat) (stop : Nat) :
    workPrefix work (stop + 1) = workPrefix work stop + work stop := by
  simp only [workPrefix, Finset.sum_range_succ]

def ScanOutcome (count : Nat) (work : Nat → Nat) (good : Nat → Prop)
    (fault : Nat → error.Budget → symbolic.error.SymbolicError → Prop) (budget : error.Budget)
    (result : core.result.Result error.Budget symbolic.error.SymbolicError) : Prop :=
  match result with
  | .Ok remaining => (∀ index, index < count → good index) ∧
      remaining.remaining.val + workPrefix work count = budget.remaining.val
  | .Err failure => ∃ index, index < count ∧ (∀ prior, prior < index → good prior) ∧
      ∃ current : error.Budget, current.remaining.val + workPrefix work index = budget.remaining.val ∧
        fault index current failure

def CellGood (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (node mask weight residue : Nat) : Prop :=
  equationSafe layout candidate node mask weight residue ∧
    Arithmetic.decodeCutoff (Representation.cutoff layout candidate node mask residue) =
      equationValue layout candidate node mask weight residue

def ResidueFault (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (node mask weight : Std.Usize) (index : Nat) (budget : error.Budget)
    (failure : symbolic.error.SymbolicError) : Prop :=
  ∃ residue : Std.Usize, residue.val = index ∧
    ((failure = .Refused Intuit.workRefusal ∧ budget.remaining.val = 0) ∨
      ∃ spent : error.Budget, spent.remaining.val + 1 = budget.remaining.val ∧
        ((∃ refusal, failure = .Refused refusal ∧
          EquationOutcome layout candidate node mask weight residue spent (.Err refusal)) ∨
        ∃ expected remaining,
          EquationOutcome layout candidate node mask weight residue spent (.Ok (expected, remaining)) ∧
          failure = .Rejected (.Equation node mask residue expected
            (Representation.cutoff layout candidate node.val mask.val residue.val)) ∧
          Representation.cutoff layout candidate node.val mask.val residue.val ≠ expected))

def ResidueOutcome (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (node mask weight : Std.Usize) (budget : error.Budget)
    (result : core.result.Result error.Budget symbolic.error.SymbolicError) : Prop :=
  ScanOutcome layout.delta.val (fun _ => 1 + equationWork layout node.val)
    (CellGood layout candidate node.val mask.val weight.val)
    (ResidueFault layout candidate node mask weight) budget result

theorem cutoff_ne (left right : symbolic.SymbolicCutoff) :
    ∃ different, core.cmp.PartialEq.ne.trait_default
      symbolic.SymbolicCutoff.Insts.CoreCmpPartialEqSymbolicCutoff left right = ok different ∧
      (different = true ↔ left ≠ right) := by
  cases left with
  | Infinity =>
    cases right with
    | Infinity =>
      refine ⟨false, ?_, by simp⟩
      simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        symbolic.SymbolicCutoff.Insts.CoreCmpPartialEqSymbolicCutoff.eq,
        symbolic.SymbolicCutoff.read_discriminant, bind_tc_ok]
    | Finite value =>
      refine ⟨true, ?_, by simp⟩
      simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        symbolic.SymbolicCutoff.Insts.CoreCmpPartialEqSymbolicCutoff.eq,
        symbolic.SymbolicCutoff.read_discriminant, bind_tc_ok]
  | Finite value =>
    cases right with
    | Infinity =>
      refine ⟨true, ?_, by simp⟩
      simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        symbolic.SymbolicCutoff.Insts.CoreCmpPartialEqSymbolicCutoff.eq,
        symbolic.SymbolicCutoff.read_discriminant, bind_tc_ok]
    | Finite other =>
      refine ⟨decide (value ≠ other), ?_, by simp⟩
      simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        symbolic.SymbolicCutoff.Insts.CoreCmpPartialEqSymbolicCutoff.eq,
        symbolic.SymbolicCutoff.read_discriminant, core.cmp.impls.PartialEqUsize.eq, bind_tc_ok, lift]
      exact ⟨fun equal => congrArg UScalar.val equal, UScalar.eq_of_val_eq⟩

theorem residues {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (node mask weight : Std.Usize) (budget : error.Budget)
    (nodeBound : node.val < layout.formula.nodes.val.length) (maskBound : mask.val < layout.masks.val)
    (weightExact : weight.val = Phase.weightPrefix layout.weights mask layout.weights.val.length) :
    ∃ result, symbolic.rows.mask_residues layout candidate node mask weight budget = ok result ∧
      ResidueOutcome layout candidate node mask weight budget result := by
  let inv := fun state : error.Budget × Std.Usize => state.2.val ≤ layout.delta.val ∧
    (∀ prior, prior < state.2.val → CellGood layout candidate node.val mask.val weight.val prior) ∧
    state.1.remaining.val + workPrefix (fun _ => 1 + equationWork layout node.val) state.2.val = budget.remaining.val
  unfold symbolic.rows.mask_residues symbolic.rows.mask_residues_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => layout.delta.val - state.2.val)
  · rintro ⟨current, residue⟩ ⟨bound, checked, account⟩
    dsimp at bound checked account ⊢
    rw [symbolic.rows.mask_residues_loop.body]
    by_cases active : residue < layout.delta
    · have residueBound : residue.val < layout.delta.val := by scalar_tac
      simp only [if_pos active]
      obtain ⟨spent, spentRun, spentOutcome⟩ := Intuit.spend current
      rw [spentRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok, spec_ok,
          ResidueOutcome, ScanOutcome]
        exact ⟨residue.val, residueBound, checked, current, account, residue, rfl,
          Or.inl ⟨congrArg _ spentOutcome.1, spentOutcome.2⟩⟩
      | Ok remaining =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        obtain ⟨evaluated, equationRun, equationOutcome⟩ := equation prepared tables node mask weight residue
          remaining nodeBound maskBound residueBound weightExact
        rw [equationRun]
        simp only [bind_tc_ok]
        cases evaluated with
        | Err refusal =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok, spec_ok,
            ResidueOutcome, ScanOutcome]
          exact ⟨residue.val, residueBound, checked, current, account, residue, rfl,
            Or.inr ⟨remaining, spentOutcome, Or.inl ⟨refusal, rfl, equationOutcome⟩⟩⟩
        | Ok pair =>
          simp only [bind_tc_ok]
          dsimp only [Std.uncurry]
          obtain ⟨position, indexRun, positionExact, _⟩ := Access.index prepared node mask residue
            nodeBound maskBound residueBound
          rw [indexRun]
          simp only [bind_tc_ok]
          rw [Access.cutoff_index prepared tables node mask residue position nodeBound maskBound residueBound positionExact,
            bind_tc_ok]
          obtain ⟨different, differentRun, differentMeaning⟩ := cutoff_ne
            (Representation.cutoff layout candidate node.val mask.val residue.val) pair.1
          rw [differentRun, bind_tc_ok]
          by_cases mismatch : different = true
          · simp only [if_pos mismatch, spec_ok, ResidueOutcome, ScanOutcome]
            exact ⟨residue.val, residueBound, checked, current, account, residue, rfl,
              Or.inr ⟨remaining, spentOutcome,
                Or.inr ⟨pair.1, pair.2, equationOutcome, rfl, differentMeaning.mp mismatch⟩⟩⟩
          · simp only [if_neg mismatch]
            have same : Representation.cutoff layout candidate node.val mask.val residue.val = pair.1 := by
              exact not_ne_iff.mp (fun unequal => mismatch (differentMeaning.mpr unequal))
            obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := residue) (y := 1#usize) (by scalar_tac))
            have nv : next.val = residue.val + 1 := by simpa using nextValue
            rw [nextRun]
            simp only [bind_tc_ok, spec_ok]
            dsimp [inv]
            refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
            · intro prior priorBound
              by_cases earlier : prior < residue.val
              · exact checked prior earlier
              · have equal : prior = residue.val := by omega
                rw [equal]
                exact ⟨equationOutcome.2.1, same ▸ equationOutcome.1⟩
            · rw [nv, workPrefix_succ]
              have evaluatedAccount : pair.2.remaining.val + equationWork layout node.val = remaining.remaining.val :=
                equationOutcome.2.2
              omega
    · have reached : residue.val = layout.delta.val := by scalar_tac
      simp only [if_neg active, spec_ok, ResidueOutcome, ScanOutcome]
      exact ⟨fun prior priorBound => checked prior (by omega), by simpa only [reached] using account⟩
  · simp [inv, workPrefix_zero]

def maskWork (layout : symbolic.check.Layout) (node : Nat) : Nat :=
  1 + layout.weights.val.length + workPrefix (fun _ => 1 + equationWork layout node) layout.delta.val

def MaskGood (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (node : Nat) (mask : Std.Usize) : Prop :=
  ∀ residue, residue < layout.delta.val →
    CellGood layout candidate node mask.val
      (Phase.weightPrefix layout.weights mask layout.weights.val.length) residue

def MaskFault (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (node : Std.Usize) (index : Nat) (budget : error.Budget) (failure : symbolic.error.SymbolicError) : Prop :=
  ∃ mask : Std.Usize, mask.val = index ∧
    ((failure = .Refused Intuit.workRefusal ∧ budget.remaining.val = 0) ∨
      ∃ spent : error.Budget, spent.remaining.val + 1 = budget.remaining.val ∧
        ((∃ refusal, failure = .Refused refusal ∧ Phase.WeightOutcome layout.weights mask spent (.Err refusal)) ∨
        ∃ weight remaining,
          Phase.WeightOutcome layout.weights mask spent (.Ok (weight, remaining)) ∧
          ResidueOutcome layout candidate node mask weight remaining (.Err failure)))

def MasksOutcome (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (node : Std.Usize) (budget : error.Budget)
    (result : core.result.Result error.Budget symbolic.error.SymbolicError) : Prop :=
  ScanOutcome layout.masks.val (fun _ => maskWork layout node.val)
    (fun index => ∀ mask : Std.Usize, mask.val = index → MaskGood layout candidate node.val mask)
    (MaskFault layout candidate node) budget result

theorem masks {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (node : Std.Usize) (budget : error.Budget) (nodeBound : node.val < layout.formula.nodes.val.length) :
    ∃ result, symbolic.rows.node_masks layout candidate node budget = ok result ∧
      MasksOutcome layout candidate node budget result := by
  have width : layout.weights.val.length < Usize.numBits := by
    rw [prepared.weightsLength]; exact Intuit.Dense.Access.power_width _ prepared.masksEq
  let inv := fun state : error.Budget × Std.Usize => state.2.val ≤ layout.masks.val ∧
    (∀ prior, prior < state.2.val → ∀ mask : Std.Usize, mask.val = prior → MaskGood layout candidate node.val mask) ∧
    state.1.remaining.val + workPrefix (fun _ => maskWork layout node.val) state.2.val = budget.remaining.val
  unfold symbolic.rows.node_masks symbolic.rows.node_masks_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => layout.masks.val - state.2.val)
  · rintro ⟨current, mask⟩ ⟨bound, checked, account⟩
    dsimp at bound checked account ⊢
    rw [symbolic.rows.node_masks_loop.body]
    by_cases active : mask < layout.masks
    · have maskBound : mask.val < layout.masks.val := by scalar_tac
      simp only [if_pos active]
      obtain ⟨spent, spentRun, spentOutcome⟩ := Intuit.spend current
      rw [spentRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok, spec_ok,
          MasksOutcome, ScanOutcome]
        exact ⟨mask.val, maskBound, checked, current, account, mask, rfl,
          Or.inl ⟨congrArg _ spentOutcome.1, spentOutcome.2⟩⟩
      | Ok remaining =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        obtain ⟨weighted, weightRun, weightOutcome⟩ := Phase.weight layout.weights mask remaining width
          (le_trans (Phase.weightPrefix_le_sum _ _) prepared.weightsFit)
        rw [weightRun]
        simp only [bind_tc_ok]
        cases weighted with
        | Err refusal =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok, spec_ok,
            MasksOutcome, ScanOutcome]
          exact ⟨mask.val, maskBound, checked, current, account, mask, rfl,
            Or.inr ⟨remaining, spentOutcome, Or.inl ⟨refusal, rfl, weightOutcome⟩⟩⟩
        | Ok pair =>
          simp only [bind_tc_ok]
          dsimp only [Std.uncurry]
          obtain ⟨result, residueRun, residueOutcome⟩ := residues prepared tables node mask pair.1 pair.2
            nodeBound maskBound weightOutcome.1
          rw [residueRun]
          simp only [bind_tc_ok]
          cases result with
          | Err failure =>
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, bind_tc_ok, spec_ok, MasksOutcome, ScanOutcome]
            exact ⟨mask.val, maskBound, checked, current, account, mask, rfl,
              Or.inr ⟨remaining, spentOutcome, Or.inr ⟨pair.1, pair.2, weightOutcome, residueOutcome⟩⟩⟩
          | Ok final =>
            simp only [bind_tc_ok]
            obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := mask) (y := 1#usize) (by scalar_tac))
            have nv : next.val = mask.val + 1 := by simpa using nextValue
            rw [nextRun]
            simp only [bind_tc_ok, spec_ok]
            dsimp [inv]
            refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
            · intro prior priorBound other sameIndex
              by_cases earlier : prior < mask.val
              · exact checked prior earlier other sameIndex
              · have equal : prior = mask.val := by omega
                have same : other = mask := UScalar.eq_of_val_eq (sameIndex.trans equal)
                subst other
                intro residue residueBound
                simpa only [weightOutcome.1] using residueOutcome.1 residue residueBound
            · rw [nv, workPrefix_succ]
              have weightAccount : pair.2.remaining.val + layout.weights.val.length = remaining.remaining.val :=
                weightOutcome.2
              have residueAccount : final.remaining.val +
                  workPrefix (fun _ => 1 + equationWork layout node.val) layout.delta.val = pair.2.remaining.val :=
                residueOutcome.2
              have stepAccount : final.remaining.val + maskWork layout node.val = current.remaining.val := by
                unfold maskWork
                omega
              omega
    · have reached : mask.val = layout.masks.val := by scalar_tac
      simp only [if_neg active, spec_ok, MasksOutcome, ScanOutcome]
      exact ⟨fun prior priorBound => checked prior (by omega), by simpa only [reached] using account⟩
  · simp [inv, workPrefix_zero]

def nodeWork (layout : symbolic.check.Layout) (node : Nat) : Nat :=
  1 + workPrefix (fun _ => maskWork layout node) layout.masks.val

def NodeGood (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate) (node : Nat) : Prop :=
  ∀ mask : Std.Usize, mask.val < layout.masks.val → MaskGood layout candidate node mask

def NodeFault (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (index : Nat) (budget : error.Budget) (failure : symbolic.error.SymbolicError) : Prop :=
  ∃ node : Std.Usize, node.val = index ∧
    ((failure = .Refused Intuit.workRefusal ∧ budget.remaining.val = 0) ∨
      ∃ spent : error.Budget, spent.remaining.val + 1 = budget.remaining.val ∧
        MasksOutcome layout candidate node spent (.Err failure))

def CheckOutcome (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (budget : error.Budget) (result : core.result.Result error.Budget symbolic.error.SymbolicError) : Prop :=
  ScanOutcome layout.formula.nodes.val.length (nodeWork layout) (NodeGood layout candidate)
    (NodeFault layout candidate) budget result

theorem check {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (budget : error.Budget) :
    ∃ result, symbolic.rows.check layout candidate budget = ok result ∧
      CheckOutcome layout candidate budget result := by
  let inv := fun state : error.Budget × Std.Usize => state.2.val ≤ layout.formula.nodes.val.length ∧
    (∀ prior, prior < state.2.val → NodeGood layout candidate prior) ∧
    state.1.remaining.val + workPrefix (nodeWork layout) state.2.val = budget.remaining.val
  unfold symbolic.rows.check symbolic.rows.check_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => layout.formula.nodes.val.length - state.2.val)
  · rintro ⟨current, node⟩ ⟨bound, checked, account⟩
    dsimp at bound checked account ⊢
    rw [symbolic.rows.check_loop.body, formula.Formula.impl.nodes, bind_tc_ok]
    by_cases active : node < Slice.len layout.formula.nodes
    · have nodeBound : node.val < layout.formula.nodes.val.length := by scalar_tac
      simp only [if_pos active]
      obtain ⟨spent, spentRun, spentOutcome⟩ := Intuit.spend current
      rw [spentRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok, spec_ok,
          CheckOutcome, ScanOutcome]
        exact ⟨node.val, nodeBound, checked, current, account, node, rfl,
          Or.inl ⟨congrArg _ spentOutcome.1, spentOutcome.2⟩⟩
      | Ok remaining =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        obtain ⟨result, maskRun, maskOutcome⟩ := masks prepared tables node remaining nodeBound
        rw [maskRun]
        simp only [bind_tc_ok]
        cases result with
        | Err failure =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok, spec_ok, CheckOutcome, ScanOutcome]
          exact ⟨node.val, nodeBound, checked, current, account, node, rfl,
            Or.inr ⟨remaining, spentOutcome, maskOutcome⟩⟩
        | Ok final =>
          simp only [bind_tc_ok]
          obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := node) (y := 1#usize) (by scalar_tac))
          have nv : next.val = node.val + 1 := by simpa using nextValue
          rw [nextRun]
          simp only [bind_tc_ok, spec_ok]
          dsimp [inv]
          refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
          · intro prior priorBound
            by_cases earlier : prior < node.val
            · exact checked prior earlier
            · have equal : prior = node.val := by omega
              rw [equal]
              intro mask maskBound
              exact maskOutcome.1 mask.val maskBound mask rfl
          · rw [nv, workPrefix_succ]
            have maskAccount : final.remaining.val +
                workPrefix (fun _ => maskWork layout node.val) layout.masks.val = remaining.remaining.val := maskOutcome.2
            have stepAccount : final.remaining.val + nodeWork layout node.val = current.remaining.val := by
              unfold nodeWork
              omega
            omega
    · have reached : node.val = layout.formula.nodes.val.length := by scalar_tac
      simp only [if_neg active, spec_ok, CheckOutcome, ScanOutcome]
      exact ⟨fun prior priorBound => checked prior (by omega), by simpa only [reached] using account⟩
  · simp [inv, workPrefix_zero]

theorem node_equation {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (node : Fin layout.formula.nodes.val.length) (checked : NodeGood layout candidate node.val) :
    Minerva.Intuit.SymbolicForcing.NodeEquation (Representation.cost prepared) (Representation.menu prepared)
      (Representation.menu_nonempty prepared) (Representation.phase layout) (Representation.neutral prepared tables)
      (fun earlier : Fin node.val => Representation.row prepared tables ⟨earlier.val, lt_trans earlier.isLt node.isLt⟩)
      (Representation.row prepared tables node)
      (Intuit.Formula.instruction layout.formula.nodes.val[node.val] (prepared.formulaValid node)) := by
  have pointwise : ∀ mask : Fin (2 ^ layout.formula.atoms.val),
      ∀ residue : Minerva.Intuit.SymbolicForcing.Residue (Representation.menu prepared)
        (Representation.menu_nonempty prepared),
      Representation.row prepared tables node (Encoding.decodeMask mask) residue =
        equationValue layout candidate node.val mask.val
          ((Representation.cost prepared).sum (Encoding.decodeMask mask)) residue.val := by
    intro mask residue
    have inside : mask.val < layout.masks.val := by rw [prepared.masksEq]; exact mask.isLt
    have small : mask.val < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
    let word := Usize.ofNatCore mask.val small
    have wordBound : word.val < layout.masks.val := inside
    have residueBound : residue.val < layout.delta.val := by rw [Representation.delta_eq prepared]; exact residue.isLt
    have equalMask : (⟨word.val, by rw [← prepared.masksEq]; exact wordBound⟩ : Fin (2 ^ layout.formula.atoms.val)) = mask := rfl
    have weightValue := Phase.weightPrefix_cost prepared word wordBound
    rw [equalMask] at weightValue
    have cell := checked word wordBound residue.val residueBound
    have wordValue : word.val = mask.val := rfl
    rw [Representation.row_decode]
    simpa only [weightValue, wordValue] using cell.2
  have decode : ∀ raw : formula.Node,
      ∀ valid : Intuit.Formula.NodeValid layout.formula.atoms.val node.val raw,
      layout.formula.nodes.val.getD node.val .Bottom = raw →
      Minerva.Intuit.SymbolicForcing.NodeEquation (Representation.cost prepared) (Representation.menu prepared)
        (Representation.menu_nonempty prepared) (Representation.phase layout) (Representation.neutral prepared tables)
        (fun earlier : Fin node.val => Representation.row prepared tables ⟨earlier.val, lt_trans earlier.isLt node.isLt⟩)
        (Representation.row prepared tables node) (Intuit.Formula.instruction raw valid) := by
    intro raw valid selected
    cases raw with
    | Atom atom =>
      change Representation.row prepared tables node =
        Minerva.Intuit.SymbolicForcing.atomRow (Representation.menu prepared)
          (Representation.menu_nonempty prepared) ⟨atom.val, valid⟩
      funext atoms residue
      have cell := pointwise (Encoding.encodeMask atoms) residue
      simp only [Encoding.decode_encode, equationValue, selected] at cell
      have member : (Encoding.encodeMask atoms).val.testBit atom.val = true ↔
          (⟨atom.val, valid⟩ : Fin layout.formula.atoms.val) ∈ atoms := by
        simpa only [Encoding.decode_encode] using
          (Encoding.mem_decodeMask (Encoding.encodeMask atoms) ⟨atom.val, valid⟩).symm
      change Representation.row prepared tables node atoms residue =
        if (⟨atom.val, valid⟩ : Fin layout.formula.atoms.val) ∈ atoms then ⊤ else (residue.val : WithTop Nat)
      simpa only [member] using cell
    | Bottom =>
      change Representation.row prepared tables node =
        Minerva.Intuit.SymbolicForcing.bottomRow (Representation.menu prepared) (Representation.menu_nonempty prepared)
      funext atoms residue
      change Representation.row prepared tables node atoms residue = (residue.val : WithTop Nat)
      have cell := pointwise (Encoding.encodeMask atoms) residue
      simpa only [Encoding.decode_encode, equationValue, selected] using cell
    | Top =>
      change Representation.row prepared tables node =
        Minerva.Intuit.SymbolicForcing.topRow (Representation.menu prepared) (Representation.menu_nonempty prepared)
      funext atoms residue
      have cell := pointwise (Encoding.encodeMask atoms) residue
      simpa only [Encoding.decode_encode, equationValue, selected,
        Minerva.Intuit.SymbolicForcing.topRow] using cell
    | And left right =>
      change ∀ atoms residue, Representation.row prepared tables node atoms residue =
        min (Representation.row prepared tables ⟨left.val, lt_trans valid.1 node.isLt⟩ atoms residue)
          (Representation.row prepared tables ⟨right.val, lt_trans valid.2 node.isLt⟩ atoms residue)
      intro atoms residue
      have cell := pointwise (Encoding.encodeMask atoms) residue
      simpa only [Encoding.decode_encode, equationValue, selected, Representation.row] using cell
    | Or left right =>
      change ∀ atoms residue, Representation.row prepared tables node atoms residue =
        max (Representation.row prepared tables ⟨left.val, lt_trans valid.1 node.isLt⟩ atoms residue)
          (Representation.row prepared tables ⟨right.val, lt_trans valid.2 node.isLt⟩ atoms residue)
      intro atoms residue
      have cell := pointwise (Encoding.encodeMask atoms) residue
      simpa only [Encoding.decode_encode, equationValue, selected, Representation.row] using cell
    | Imp left right =>
      change Minerva.Intuit.SymbolicForcing.ImpEquation (Representation.menu prepared)
        (Representation.menu_nonempty prepared) (Representation.cost prepared) (Representation.phase layout)
        (Representation.neutral prepared tables)
        (Representation.row prepared tables ⟨left.val, lt_trans valid.1 node.isLt⟩)
        (Representation.row prepared tables ⟨right.val, lt_trans valid.2 node.isLt⟩)
        (Representation.row prepared tables node)
      intro atoms residue
      have cell := pointwise (Encoding.encodeMask atoms) residue
      simp only [Encoding.decode_encode, equationValue, selected] at cell
      have neutral := Predecessors.neutralPrefix_decode prepared tables
        ⟨left.val, lt_trans valid.1 node.isLt⟩ ⟨right.val, lt_trans valid.2 node.isLt⟩
        (Encoding.encodeMask atoms) residue
      have acquisition := Predecessors.acquisitionPrefix_decode prepared tables node (Encoding.encodeMask atoms) residue
        ((Representation.cost prepared).sum atoms) (by rw [Encoding.decode_encode])
      simp only [Encoding.decode_encode] at neutral acquisition
      rw [← neutral, ← acquisition]
      exact cell
  exact decode _ (prepared.formulaValid node) (List.getD_eq_getElem _ _ node.isLt)

theorem program_equations {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (checked : ∀ node, node < layout.formula.nodes.val.length → NodeGood layout candidate node) :
    Minerva.Intuit.SymbolicForcing.ProgramEquations (Representation.cost prepared) (Representation.menu prepared)
      (Representation.menu_nonempty prepared) (Representation.phase layout) (Representation.neutral prepared tables)
      (Representation.code prepared) (Representation.row prepared tables) :=
  Representation.programEquations_of_nodes prepared tables (fun node =>
    node_equation prepared tables node (checked node.val node.isLt))

theorem workPrefix_mono (work : Nat → Nat) {first last : Nat} (ordered : first ≤ last) :
    workPrefix work first ≤ workPrefix work last := by
  unfold workPrefix
  exact Finset.sum_le_sum_of_subset (Finset.range_mono ordered)

private theorem scan_error_impossible (count : Nat) (work : Nat → Nat) (good : Nat → Prop)
    (fault : Nat → error.Budget → symbolic.error.SymbolicError → Prop)
    (budget : error.Budget) (failure : symbolic.error.SymbolicError)
    (valid : ∀ index, index < count → good index)
    (capacity : workPrefix work count ≤ budget.remaining.val)
    (stage : ∀ index, index < count → ∀ current : error.Budget,
      good index → work index ≤ current.remaining.val → ¬ fault index current failure)
    (outcome : ScanOutcome count work good fault budget (.Err failure)) : False := by
  obtain ⟨index, inside, _, current, account, atIndex⟩ := outcome
  have untilIndex : workPrefix work index + work index ≤ workPrefix work count := by
    rw [← workPrefix_succ]
    exact workPrefix_mono work (by omega)
  exact stage index inside current (valid index inside) (by omega) atIndex

private theorem equation_error_impossible (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (node mask weight residue : Std.Usize) (budget : error.Budget) (refusal : error.Refusal)
    (safe : equationSafe layout candidate node.val mask.val weight.val residue.val)
    (capacity : equationWork layout node.val ≤ budget.remaining.val)
    (outcome : EquationOutcome layout candidate node mask weight residue budget (.Err refusal)) : False := by
  unfold EquationOutcome at outcome
  cases selected : layout.formula.nodes.val.getD node.val .Bottom with
  | Atom atom | Bottom | Top | And left right | Or left right => simp only [selected] at outcome
  | Imp left right =>
    simp only [selected, Predecessors.ImpOutcome] at outcome
    simp only [equationSafe, selected] at safe
    simp only [equationWork, selected] at capacity
    rcases outcome with neutral | ⟨remaining, account, _, acquisition⟩
    · obtain ⟨seed, inside, _, fault⟩ := neutral
      rcases fault with ⟨_, empty⟩ | ⟨_, _, overflow⟩
      · omega
      · exact overflow (safe.1 seed inside)
    · obtain ⟨atom, inside, _, fault⟩ := acquisition
      rcases fault with ⟨_, empty⟩ | ⟨_, _, overflow⟩
      · omega
      · exact overflow (safe.2 atom inside)

private theorem residue_fault_impossible (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (node mask weight : Std.Usize) (index : Nat) (budget : error.Budget) (failure : symbolic.error.SymbolicError)
    (good : CellGood layout candidate node.val mask.val weight.val index)
    (capacity : 1 + equationWork layout node.val ≤ budget.remaining.val)
    (fault : ResidueFault layout candidate node mask weight index budget failure) : False := by
  obtain ⟨residue, equal, fault⟩ := fault
  rw [← equal] at good
  rcases fault with ⟨_, empty⟩ | ⟨spent, spendAccount, evaluation⟩
  · omega
  · rcases evaluation with ⟨refusal, _, outcome⟩ | ⟨expected, remaining, outcome, _, mismatch⟩
    · exact equation_error_impossible layout candidate node mask weight residue spent refusal good.1 (by omega) outcome
    · exact mismatch (Arithmetic.decodeCutoff_injective (good.2.trans outcome.1.symm))

private theorem residues_error_impossible (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (node mask weight : Std.Usize) (budget : error.Budget) (failure : symbolic.error.SymbolicError)
    (valid : ∀ residue, residue < layout.delta.val → CellGood layout candidate node.val mask.val weight.val residue)
    (capacity : workPrefix (fun _ => 1 + equationWork layout node.val) layout.delta.val ≤ budget.remaining.val)
    (outcome : ResidueOutcome layout candidate node mask weight budget (.Err failure)) : False :=
  scan_error_impossible _ _ _ _ budget failure valid capacity (fun index _ current good fit =>
    residue_fault_impossible layout candidate node mask weight index current failure good fit) outcome

private theorem mask_fault_impossible (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (node : Std.Usize) (index : Nat) (budget : error.Budget) (failure : symbolic.error.SymbolicError)
    (good : ∀ mask : Std.Usize, mask.val = index → MaskGood layout candidate node.val mask)
    (capacity : maskWork layout node.val ≤ budget.remaining.val)
    (fault : MaskFault layout candidate node index budget failure) : False := by
  obtain ⟨mask, equal, fault⟩ := fault
  have valid := good mask equal
  unfold maskWork at capacity
  rcases fault with ⟨_, empty⟩ | ⟨spent, spendAccount, evaluation⟩
  · omega
  · rcases evaluation with ⟨refusal, _, outcome⟩ | ⟨weight, remaining, weightOutcome, residueOutcome⟩
    · have short := outcome.2
      omega
    · have fit : workPrefix (fun _ => 1 + equationWork layout node.val) layout.delta.val ≤ remaining.remaining.val := by
        have account : remaining.remaining.val + layout.weights.val.length = spent.remaining.val := weightOutcome.2
        omega
      have checked : ∀ residue, residue < layout.delta.val →
          CellGood layout candidate node.val mask.val weight.val residue := by
        intro residue inside
        rw [weightOutcome.1]
        exact valid residue inside
      exact residues_error_impossible layout candidate node mask weight remaining failure checked fit residueOutcome

private theorem masks_error_impossible (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (node : Std.Usize) (budget : error.Budget) (failure : symbolic.error.SymbolicError)
    (valid : NodeGood layout candidate node.val)
    (capacity : workPrefix (fun _ => maskWork layout node.val) layout.masks.val ≤ budget.remaining.val)
    (outcome : MasksOutcome layout candidate node budget (.Err failure)) : False :=
  scan_error_impossible _ _ _ _ budget failure
    (fun index inside mask equal => valid mask (by omega)) capacity
    (fun index _ current good fit => mask_fault_impossible layout candidate node index current failure good fit) outcome

private theorem node_fault_impossible (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (index : Nat) (budget : error.Budget) (failure : symbolic.error.SymbolicError)
    (good : NodeGood layout candidate index) (capacity : nodeWork layout index ≤ budget.remaining.val)
    (fault : NodeFault layout candidate index budget failure) : False := by
  obtain ⟨node, equal, fault⟩ := fault
  rw [← equal] at good capacity
  unfold nodeWork at capacity
  rcases fault with ⟨_, empty⟩ | ⟨spent, spendAccount, outcome⟩
  · omega
  · exact masks_error_impossible layout candidate node spent failure good (by omega) outcome

theorem check_success_iff {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate) (budget : error.Budget) :
    (∃ remaining, symbolic.rows.check layout candidate budget = ok (.Ok remaining)) ↔
      (∀ node, node < layout.formula.nodes.val.length → NodeGood layout candidate node) ∧
        workPrefix (nodeWork layout) layout.formula.nodes.val.length ≤ budget.remaining.val := by
  obtain ⟨result, run, outcome⟩ := check prepared tables budget
  constructor
  · rintro ⟨remaining, success⟩
    have same : result = .Ok remaining := Result.ok.inj (run.symm.trans success)
    subst result
    exact ⟨outcome.1, by have account := outcome.2; omega⟩
  · rintro ⟨valid, capacity⟩
    cases result with
    | Ok remaining => exact ⟨remaining, run⟩
    | Err failure =>
      exact False.elim (scan_error_impossible _ _ _ _ budget failure valid capacity
        (fun index _ current good fit => node_fault_impossible layout candidate index current failure good fit) outcome)

theorem payloads_success_iff {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate) (budget : error.Budget) :
    (∃ remaining, symbolic.rows.payloads layout candidate.cutoffs budget = ok (.Ok remaining)) ↔
      (∀ position, position < layout.cells.val → PayloadValid layout candidate position) ∧
        layout.cells.val ≤ budget.remaining.val := by
  obtain ⟨result, run, outcome⟩ := payloads prepared tables budget
  constructor
  · rintro ⟨remaining, success⟩
    have same : result = .Ok remaining := Result.ok.inj (run.symm.trans success)
    subst result
    exact ⟨outcome.1, by have account := outcome.2; omega⟩
  · rintro ⟨valid, capacity⟩
    cases result with
    | Ok remaining => exact ⟨remaining, run⟩
    | Err failure =>
      obtain ⟨position, inside, _, fault⟩ := outcome
      rcases fault with ⟨_, short⟩ | ⟨node, mask, residue, value, _, selected, _, _, residueValue, mismatch, _⟩
      · omega
      · have congruent := valid position inside
        simp only [PayloadValid, selected] at congruent
        exact False.elim (mismatch (congruent.trans residueValue.symm))

end Minerva.Verification.Intuit.SymbolicForcing.Rows

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.PayloadValid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.PayloadValid

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.PayloadOutcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.PayloadOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.payloads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.payloads

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.payload_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.payload_valid

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.equationValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.equationValue

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.equationWork' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.equationWork

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.equationSafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.equationSafe

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.EquationOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.EquationOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.equation

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.workPrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.workPrefix

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.workPrefix_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.workPrefix_zero

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.workPrefix_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.workPrefix_succ

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.ScanOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.ScanOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.CellGood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.CellGood

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.ResidueFault' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.ResidueFault

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.ResidueOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.ResidueOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.cutoff_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.cutoff_ne

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.residues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.residues

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.maskWork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.maskWork

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.MaskGood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.MaskGood

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.MaskFault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.MaskFault

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.MasksOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.MasksOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.masks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.masks

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.nodeWork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.nodeWork

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.NodeGood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.NodeGood

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.NodeFault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.NodeFault

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.CheckOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.CheckOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.check

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.node_equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.node_equation

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.program_equations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.program_equations

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.workPrefix_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.workPrefix_mono

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.check_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.check_success_iff

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Rows.payloads_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Rows.payloads_success_iff
