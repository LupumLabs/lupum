import Minerva.Verification.Intuit.SymbolicForcing.Phase
import Minerva.Verification.Intuit.SymbolicForcing.Access
import Mathlib.Data.Fintype.Fin

/-! Native predecessor minima evaluate every candidate before taking its minimum. -/

namespace Minerva.Verification.Intuit.SymbolicForcing.Predecessors

open Aeneas Aeneas.Std Result ControlFlow WP intuit

def Fits (value : WithTop Nat) : Prop :=
  value.recTopCoe True (fun finite => finite ≤ Usize.max)

def shifted (layout : symbolic.check.Layout) (residue cost : Nat) : Nat :=
  (residue + layout.delta.val - cost % layout.delta.val) % layout.delta.val

def seedLift (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (residue : Nat) (seed : WithTop Nat) : WithTop Nat :=
  seed.recTopCoe ⊤ fun value =>
    ((value + (candidate.minima.val.getD (shifted layout residue value) 0#usize).val : Nat) : WithTop Nat)

def SeedOutcome (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (residue : Nat) (seed : symbolic.SymbolicCutoff)
    (result : core.result.Result symbolic.SymbolicCutoff error.Refusal) : Prop :=
  match result with
  | .Err refusal => refusal = .Overflow ∧ ¬ Fits (seedLift layout candidate residue (Arithmetic.decodeCutoff seed))
  | .Ok value => Arithmetic.decodeCutoff value = seedLift layout candidate residue (Arithmetic.decodeCutoff seed) ∧
      Fits (seedLift layout candidate residue (Arithmetic.decodeCutoff seed))

theorem seed_lift {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (residue : Std.Usize) (inside : residue.val < layout.delta.val) (seed : symbolic.SymbolicCutoff) :
    ∃ result, symbolic.rows.seed_lift layout candidate.minima residue seed = ok result ∧
      SeedOutcome layout candidate residue.val seed result := by
  cases seed with
  | Infinity =>
    exact ⟨_, rfl, by simp [SeedOutcome, seedLift, Arithmetic.decodeCutoff, Fits]⟩
  | Finite value =>
    rw [symbolic.rows.seed_lift]
    obtain ⟨offset, offsetRun, offsetValue⟩ := Arithmetic.shift residue value layout.delta
      prepared.deltaPositive inside
    have offsetBound : offset.val < candidate.minima.val.length := by
      rw [tables.minimaLength, offsetValue]
      exact Nat.mod_lt _ prepared.deltaPositive
    rw [offsetRun, bind_tc_ok, Intuit.slice_index candidate.minima offset 0#usize offsetBound, bind_tc_ok]
    obtain ⟨result, run, outcome⟩ := Arithmetic.increase (.Finite value)
      (candidate.minima.val.getD offset.val 0#usize)
    refine ⟨result, run, ?_⟩
    have offsetExact : offset.val = shifted layout residue.val value.val := offsetValue
    cases result with
    | Err refusal =>
      simp only [Arithmetic.IncreaseOutcome] at outcome
      obtain ⟨failure, finite, equal, overflow⟩ := outcome
      have same : finite = value := by cases equal; rfl
      subst finite
      refine ⟨failure, ?_⟩
      change ¬value.val + (candidate.minima.val.getD (shifted layout residue.val value.val) 0#usize).val ≤ Usize.max
      rw [← offsetExact]
      omega
    | Ok result =>
      simp only [Arithmetic.IncreaseOutcome] at outcome
      have decoded : Arithmetic.decodeCutoff result =
          seedLift layout candidate residue.val (Arithmetic.decodeCutoff (.Finite value)) := by
        change Arithmetic.decodeCutoff result =
          ((value.val + (candidate.minima.val.getD (shifted layout residue.val value.val) 0#usize).val : Nat) : WithTop Nat)
        rw [← offsetExact, Nat.cast_add]
        exact outcome
      refine ⟨decoded, ?_⟩
      rw [← decoded]
      cases result with
      | Infinity => trivial
      | Finite result =>
        change result.val ≤ Usize.max
        scalar_tac

def neutralCandidate (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (left right mask residue seed : Nat) : WithTop Nat :=
  let antecedent := Arithmetic.decodeCutoff (Representation.cutoff layout candidate left mask seed)
  let consequent := Arithmetic.decodeCutoff (Representation.cutoff layout candidate right mask seed)
  if consequent < antecedent then seedLift layout candidate residue consequent else ⊤

def neutralPrefix (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (left right mask residue stop : Nat) : WithTop Nat :=
  (Finset.range stop).inf (neutralCandidate layout candidate left right mask residue)

theorem neutralPrefix_zero (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (left right mask residue : Nat) : neutralPrefix layout candidate left right mask residue 0 = ⊤ := by
  simp [neutralPrefix]

theorem neutralPrefix_succ (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (left right mask residue stop : Nat) :
    neutralPrefix layout candidate left right mask residue (stop + 1) =
      min (neutralPrefix layout candidate left right mask residue stop)
        (neutralCandidate layout candidate left right mask residue stop) := by
  simp only [neutralPrefix, Finset.range_add_one, Finset.inf_insert]
  exact min_comm _ _

def NeutralOutcome (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (left right mask residue : Std.Usize) (budget : error.Budget)
    (result : core.result.Result (symbolic.SymbolicCutoff × error.Budget) error.Refusal) : Prop :=
  match result with
  | .Ok pair => Arithmetic.decodeCutoff pair.1 =
      neutralPrefix layout candidate left.val right.val mask.val residue.val layout.delta.val ∧
      (∀ seed, seed < layout.delta.val →
        Fits (neutralCandidate layout candidate left.val right.val mask.val residue.val seed)) ∧
      pair.2.remaining.val + layout.delta.val = budget.remaining.val
  | .Err refusal => ∃ seed, seed < layout.delta.val ∧
      (∀ prior, prior < seed →
        Fits (neutralCandidate layout candidate left.val right.val mask.val residue.val prior)) ∧
      ((refusal = Intuit.workRefusal ∧ budget.remaining.val = seed) ∨
        (refusal = .Overflow ∧ seed + 1 ≤ budget.remaining.val ∧
          ¬ Fits (neutralCandidate layout candidate left.val right.val mask.val residue.val seed)))

theorem neutral {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (left right mask residue : Std.Usize) (budget : error.Budget)
    (leftBound : left.val < layout.formula.nodes.val.length)
    (rightBound : right.val < layout.formula.nodes.val.length)
    (maskBound : mask.val < layout.masks.val) (residueBound : residue.val < layout.delta.val) :
    ∃ result, symbolic.rows.neutral_predecessor layout candidate (left, right) mask residue budget = ok result ∧
      NeutralOutcome layout candidate left right mask residue budget result := by
  let inv := fun state : error.Budget × symbolic.SymbolicCutoff × Std.Usize =>
    state.2.2.val ≤ layout.delta.val ∧
      Arithmetic.decodeCutoff state.2.1 =
        neutralPrefix layout candidate left.val right.val mask.val residue.val state.2.2.val ∧
      (∀ prior, prior < state.2.2.val →
        Fits (neutralCandidate layout candidate left.val right.val mask.val residue.val prior)) ∧
      state.1.remaining.val + state.2.2.val = budget.remaining.val
  unfold symbolic.rows.neutral_predecessor symbolic.rows.neutral_predecessor_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => layout.delta.val - state.2.2.val)
  · rintro ⟨current, accumulator, seed⟩ ⟨bound, exactMinimum, safe, account⟩
    dsimp at bound exactMinimum safe account ⊢
    rw [symbolic.rows.neutral_predecessor_loop.body]
    by_cases active : seed < layout.delta
    · have seedBound : seed.val < layout.delta.val := by scalar_tac
      simp only [if_pos active]
      obtain ⟨spent, spentRun, spentOutcome⟩ := Intuit.spend current
      rw [spentRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok, NeutralOutcome]
        exact ⟨seed.val, seedBound, safe, Or.inl ⟨spentOutcome.1, by omega⟩⟩
      | Ok remaining =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        dsimp only [Std.uncurry]
        obtain ⟨leftPosition, leftRun, leftExact, _⟩ := Access.index prepared left mask seed
          leftBound maskBound seedBound
        rw [leftRun]
        simp only [bind_tc_ok]
        rw [Access.cutoff_index prepared tables left mask seed leftPosition
          leftBound maskBound seedBound leftExact, bind_tc_ok]
        obtain ⟨rightPosition, rightRun, rightExact, _⟩ := Access.index prepared right mask seed
          rightBound maskBound seedBound
        rw [rightRun]
        simp only [bind_tc_ok]
        rw [Access.cutoff_index prepared tables right mask seed rightPosition
          rightBound maskBound seedBound rightExact, bind_tc_ok, Arithmetic.less]
        simp only [bind_tc_ok, decide_eq_true_eq]
        have incrementFits : seed.val + 1 ≤ Usize.max := by scalar_tac
        obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := seed) (y := 1#usize) (by scalar_tac))
        have nv : next.val = seed.val + 1 := by simpa using nextValue
        by_cases selected :
            Arithmetic.decodeCutoff (Representation.cutoff layout candidate right.val mask.val seed.val) <
              Arithmetic.decodeCutoff (Representation.cutoff layout candidate left.val mask.val seed.val)
        · simp only [if_pos selected]
          obtain ⟨lifted, liftRun, liftOutcome⟩ := seed_lift prepared tables residue residueBound
            (Representation.cutoff layout candidate right.val mask.val seed.val)
          rw [liftRun]
          simp only [bind_tc_ok]
          cases lifted with
          | Err refusal =>
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, bind_tc_ok, spec_ok, NeutralOutcome]
            refine ⟨seed.val, seedBound, safe, Or.inr ⟨liftOutcome.1, by omega, ?_⟩⟩
            simpa only [neutralCandidate, if_pos selected] using liftOutcome.2
          | Ok lifted =>
            simp only [bind_tc_ok]
            obtain ⟨minimum, minimumRun, minimumValue⟩ := Arithmetic.minimum accumulator lifted
            rw [minimumRun, bind_tc_ok, nextRun]
            simp only [bind_tc_ok, spec_ok]
            dsimp [inv]
            refine ⟨⟨by omega, ?_, ?_, by omega⟩, by omega⟩
            · rw [nv, neutralPrefix_succ, minimumValue, exactMinimum, liftOutcome.1]
              simp only [neutralCandidate, if_pos selected]
            · intro prior priorBound
              by_cases earlier : prior < seed.val
              · exact safe prior earlier
              · have equal : prior = seed.val := by omega
                rw [equal]
                simpa only [neutralCandidate, if_pos selected] using liftOutcome.2
        · simp only [if_neg selected]
          rw [nextRun]
          simp only [bind_tc_ok, spec_ok]
          dsimp [inv]
          refine ⟨⟨by omega, ?_, ?_, by omega⟩, by omega⟩
          · rw [nv, neutralPrefix_succ]
            simp only [neutralCandidate, if_neg selected, min_top_right]
            exact exactMinimum
          · intro prior priorBound
            by_cases earlier : prior < seed.val
            · exact safe prior earlier
            · have equal : prior = seed.val := by omega
              rw [equal]
              simp only [neutralCandidate, if_neg selected]
              trivial
    · have reached : seed.val = layout.delta.val := by scalar_tac
      simp only [if_neg active, spec_ok, NeutralOutcome]
      exact ⟨by simpa only [reached] using exactMinimum,
        fun prior priorBound => safe prior (by omega), by omega⟩
  · simp [inv, neutralPrefix_zero, Arithmetic.decodeCutoff]

theorem seedLift_decode {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (residue : Minerva.Intuit.SymbolicForcing.Residue (Representation.menu prepared)
      (Representation.menu_nonempty prepared)) (seed : WithTop Nat) :
    seedLift layout candidate residue.val seed =
      Minerva.Intuit.SymbolicForcing.seedLift (Representation.menu prepared)
        (Representation.menu_nonempty prepared) (Representation.neutral prepared tables) residue seed := by
  cases seed using WithTop.recTopCoe with
  | top => rfl
  | coe value =>
    change ((value + (candidate.minima.val.getD (shifted layout residue.val value) 0#usize).val : Nat) : WithTop Nat) =
      ((value + (candidate.minima.val.getD
        (Minerva.Intuit.SymbolicForcing.shift (Representation.menu prepared)
          (Representation.menu_nonempty prepared) residue value).val 0#usize).val : Nat) : WithTop Nat)
    rw [shifted, Representation.delta_eq prepared]
    rfl

theorem neutralCandidate_decode {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (left right : Fin layout.formula.nodes.val.length) (mask : Fin (2 ^ layout.formula.atoms.val))
    (residue seed : Minerva.Intuit.SymbolicForcing.Residue (Representation.menu prepared)
      (Representation.menu_nonempty prepared)) :
    neutralCandidate layout candidate left.val right.val mask.val residue.val seed.val =
      Minerva.Intuit.SymbolicForcing.neutralCandidate (Representation.menu prepared)
        (Representation.menu_nonempty prepared) (Representation.neutral prepared tables)
        (Representation.row prepared tables left) (Representation.row prepared tables right)
        (Encoding.decodeMask mask) residue seed := by
  unfold neutralCandidate Minerva.Intuit.SymbolicForcing.neutralCandidate
  rw [Representation.row_decode, Representation.row_decode]
  dsimp only
  rw [seedLift_decode]

theorem neutralPrefix_decode {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (left right : Fin layout.formula.nodes.val.length) (mask : Fin (2 ^ layout.formula.atoms.val))
    (residue : Minerva.Intuit.SymbolicForcing.Residue (Representation.menu prepared)
      (Representation.menu_nonempty prepared)) :
    neutralPrefix layout candidate left.val right.val mask.val residue.val layout.delta.val =
      Minerva.Intuit.SymbolicForcing.neutralPredecessor (Representation.menu prepared)
        (Representation.menu_nonempty prepared) (Representation.neutral prepared tables)
        (Representation.row prepared tables left) (Representation.row prepared tables right)
        (Encoding.decodeMask mask) residue := by
  rw [neutralPrefix, Representation.delta_eq prepared]
  have enumerate : (Finset.univ (α := Minerva.Intuit.SymbolicForcing.Residue
      (Representation.menu prepared) (Representation.menu_nonempty prepared))).inf
        (fun seed => neutralCandidate layout candidate left.val right.val mask.val residue.val seed.val) =
      (Finset.range (Minerva.Intuit.SymbolicForcing.Menu.delta (Representation.menu prepared)
        (Representation.menu_nonempty prepared))).inf
          (neutralCandidate layout candidate left.val right.val mask.val residue.val) :=
    Finset.sup_fin_univ (α := OrderDual (WithTop Nat)) _
  rw [← enumerate]
  unfold Minerva.Intuit.SymbolicForcing.neutralPredecessor
  apply Finset.inf_congr rfl
  intro seed _
  exact neutralCandidate_decode prepared tables left right mask residue seed

theorem set_bit {layout : symbolic.check.Layout} (prepared : Representation.Prepared layout)
    (mask atom : Std.Usize) (maskBound : mask.val < layout.masks.val)
    (atomBound : atom.val < layout.formula.atoms.val) :
    ∃ bit, (1#usize <<< atom) = ok bit ∧
      (mask ||| bit).val = mask.val ||| 2 ^ atom.val ∧
      (mask ||| bit).val < layout.masks.val := by
  have bitBound : atom.val < Usize.numBits :=
    lt_trans atomBound (Intuit.Dense.Access.power_width _ prepared.masksEq)
  obtain ⟨bit, bitRun, bitValue, _⟩ := spec_imp_exists
    (Std.Usize.ShiftLeft_spec 1#usize atom (by simpa [Usize.numBits] using bitBound))
  have bitExact : bit.val = 2 ^ atom.val := by
    rw [bitValue, Nat.shiftLeft_eq]
    change (1 * 2 ^ atom.val) % Usize.size = 2 ^ atom.val
    rw [Nat.one_mul]
    apply Nat.mod_eq_of_lt
    rw [Usize.size]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) bitBound
  refine ⟨bit, bitRun, ?_, ?_⟩
  · rw [UScalar.val_or, bitExact]
  · rw [UScalar.val_or, bitExact, prepared.masksEq]
    exact Encoding.setBit_bound
      ⟨mask.val, by rw [← prepared.masksEq]; exact maskBound⟩ ⟨atom.val, atomBound⟩

theorem insert_weight {layout : symbolic.check.Layout} (prepared : Representation.Prepared layout)
    (mask inserted atom : Std.Usize) (maskBound : mask.val < layout.masks.val)
    (atomBound : atom.val < layout.formula.atoms.val)
    (insertedExact : inserted.val = mask.val ||| 2 ^ atom.val)
    (missing : ¬mask.val.testBit atom.val) :
    Phase.weightPrefix layout.weights inserted layout.weights.val.length =
      Phase.weightPrefix layout.weights mask layout.weights.val.length +
        (layout.weights.val.getD atom.val 0#usize).val := by
  let encoded : Fin (2 ^ layout.formula.atoms.val) :=
    ⟨mask.val, by rw [← prepared.masksEq]; exact maskBound⟩
  let coordinate : Fin layout.formula.atoms.val := ⟨atom.val, atomBound⟩
  have insertedBound : inserted.val < layout.masks.val := by
    rw [insertedExact, prepared.masksEq]
    exact Encoding.setBit_bound encoded coordinate
  have insertedIndex : (⟨inserted.val, by rw [← prepared.masksEq]; exact insertedBound⟩ :
      Fin (2 ^ layout.formula.atoms.val)) = Encoding.setBit encoded coordinate := by
    apply Fin.ext
    exact insertedExact
  have absent : coordinate ∉ Encoding.decodeMask encoded := by
    simpa only [Encoding.mem_decodeMask] using missing
  have grow := Encoding.cost_sum_setBit (Representation.cost prepared) encoded coordinate absent
  rw [Phase.weightPrefix_cost prepared inserted insertedBound,
    Phase.weightPrefix_cost prepared mask maskBound, insertedIndex, grow]
  have atomInWeights : atom.val < layout.weights.val.length := by
    rw [prepared.weightsLength]
    exact atomBound
  change (Representation.cost prepared).weight coordinate +
      (Representation.cost prepared).sum (Encoding.decodeMask encoded) =
    (Representation.cost prepared).sum (Encoding.decodeMask encoded) +
      (layout.weights.val.getD atom.val 0#usize).val
  rw [Nat.add_comm]
  congr 1
  simp only [Representation.cost, coordinate, List.getD_eq_getElem _ _ atomInWeights]

def acquisitionCost (layout : symbolic.check.Layout) (weight atom : Nat) : Nat :=
  ((weight + (layout.weights.val.getD atom 0#usize).val - layout.phase.lo.val) ⌈/⌉ layout.modulus.val) -
    ((weight - layout.phase.lo.val) ⌈/⌉ layout.modulus.val)

def acquisitionCandidate (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (node mask weight residue atom : Nat) : WithTop Nat :=
  if mask.testBit atom then ⊤ else
    let cost := acquisitionCost layout weight atom
    Arithmetic.decodeCutoff (Representation.cutoff layout candidate node (mask ||| 2 ^ atom)
      (shifted layout residue cost)) + (cost : WithTop Nat)

def acquisitionPrefix (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (node mask weight residue stop : Nat) : WithTop Nat :=
  (Finset.range stop).inf (acquisitionCandidate layout candidate node mask weight residue)

theorem acquisitionPrefix_zero (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (node mask weight residue : Nat) :
    acquisitionPrefix layout candidate node mask weight residue 0 = ⊤ := by simp [acquisitionPrefix]

theorem acquisitionPrefix_succ (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (node mask weight residue stop : Nat) :
    acquisitionPrefix layout candidate node mask weight residue (stop + 1) =
      min (acquisitionPrefix layout candidate node mask weight residue stop)
        (acquisitionCandidate layout candidate node mask weight residue stop) := by
  simp only [acquisitionPrefix, Finset.range_add_one, Finset.inf_insert]
  exact min_comm _ _

def AcquisitionOutcome (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (node mask weight residue : Std.Usize) (budget : error.Budget)
    (result : core.result.Result (symbolic.SymbolicCutoff × error.Budget) error.Refusal) : Prop :=
  match result with
  | .Ok pair => Arithmetic.decodeCutoff pair.1 =
      acquisitionPrefix layout candidate node.val mask.val weight.val residue.val layout.weights.val.length ∧
      (∀ atom, atom < layout.weights.val.length →
        Fits (acquisitionCandidate layout candidate node.val mask.val weight.val residue.val atom)) ∧
      pair.2.remaining.val + layout.weights.val.length = budget.remaining.val
  | .Err refusal => ∃ atom, atom < layout.weights.val.length ∧
      (∀ prior, prior < atom →
        Fits (acquisitionCandidate layout candidate node.val mask.val weight.val residue.val prior)) ∧
      ((refusal = Intuit.workRefusal ∧ budget.remaining.val = atom) ∨
        (refusal = .Overflow ∧ atom + 1 ≤ budget.remaining.val ∧
          ¬ Fits (acquisitionCandidate layout candidate node.val mask.val weight.val residue.val atom)))

def IncreaseOutcome (seed : symbolic.SymbolicCutoff) (cost : Std.Usize)
    (result : core.result.Result symbolic.SymbolicCutoff error.Refusal) : Prop :=
  match result with
  | .Err refusal => refusal = .Overflow ∧
      ¬ Fits (Arithmetic.decodeCutoff seed + (cost.val : WithTop Nat))
  | .Ok value => Arithmetic.decodeCutoff value = Arithmetic.decodeCutoff seed + (cost.val : WithTop Nat) ∧
      Fits (Arithmetic.decodeCutoff seed + (cost.val : WithTop Nat))

theorem increase (seed : symbolic.SymbolicCutoff) (cost : Std.Usize) :
    ∃ result, symbolic.arithmetic.increase seed cost = ok result ∧ IncreaseOutcome seed cost result := by
  obtain ⟨result, run, outcome⟩ := Arithmetic.increase seed cost
  refine ⟨result, run, ?_⟩
  cases result with
  | Err refusal =>
    obtain ⟨failure, value, equal, overflow⟩ := outcome
    subst seed
    refine ⟨failure, ?_⟩
    change ¬Fits ((value.val : WithTop Nat) + (cost.val : WithTop Nat))
    rw [← Nat.cast_add]
    change ¬value.val + cost.val ≤ Usize.max
    omega
  | Ok value =>
    refine ⟨outcome, ?_⟩
    rw [← outcome]
    cases value with
    | Infinity => trivial
    | Finite value => change value.val ≤ Usize.max; scalar_tac

theorem acquisition {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (node mask weight residue : Std.Usize) (budget : error.Budget)
    (nodeBound : node.val < layout.formula.nodes.val.length)
    (maskBound : mask.val < layout.masks.val) (residueBound : residue.val < layout.delta.val)
    (weightExact : weight.val = Phase.weightPrefix layout.weights mask layout.weights.val.length) :
    ∃ result, symbolic.rows.acquisition_predecessor layout candidate.cutoffs node mask weight residue budget = ok result ∧
      AcquisitionOutcome layout candidate node mask weight residue budget result := by
  unfold symbolic.rows.acquisition_predecessor
  obtain ⟨sourceLevel, sourceRun, sourceValue⟩ := Arithmetic.level weight layout.phase.lo layout.modulus
    prepared.modulusPositive
  rw [sourceRun]
  simp only [bind_tc_ok]
  unfold symbolic.rows.acquisition_loop
  dsimp only [Std.uncurry]
  unfold symbolic.rows.acquisition_loop_loop
  let inv := fun state : error.Budget × symbolic.SymbolicCutoff × Std.Usize =>
    state.2.2.val ≤ layout.weights.val.length ∧
      Arithmetic.decodeCutoff state.2.1 =
        acquisitionPrefix layout candidate node.val mask.val weight.val residue.val state.2.2.val ∧
      (∀ prior, prior < state.2.2.val →
        Fits (acquisitionCandidate layout candidate node.val mask.val weight.val residue.val prior)) ∧
      state.1.remaining.val + state.2.2.val = budget.remaining.val
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => layout.weights.val.length - state.2.2.val)
  · rintro ⟨current, accumulator, atom⟩ ⟨bound, exactMinimum, safe, account⟩
    dsimp at bound exactMinimum safe account ⊢
    rw [symbolic.rows.acquisition_loop_loop.body]
    by_cases active : atom < Slice.len layout.weights
    · have atomInWeights : atom.val < layout.weights.val.length := by scalar_tac
      have atomBound : atom.val < layout.formula.atoms.val := by
        rw [← prepared.weightsLength]; exact atomInWeights
      have bitBound : atom.val < Usize.numBits :=
        lt_trans atomBound (Intuit.Dense.Access.power_width _ prepared.masksEq)
      simp only [if_pos active]
      obtain ⟨spent, spentRun, spentOutcome⟩ := Intuit.spend current
      rw [spentRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok, AcquisitionOutcome]
        exact ⟨atom.val, atomInWeights, safe, Or.inl ⟨spentOutcome.1, by omega⟩⟩
      | Ok remaining =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        rw [Arithmetic.contains mask atom bitBound, bind_tc_ok]
        have incrementFits : atom.val + 1 ≤ Usize.max := by scalar_tac
        obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := atom) (y := 1#usize) (by scalar_tac))
        have nv : next.val = atom.val + 1 := by simpa using nextValue
        by_cases present : mask.val.testBit atom.val
        · simp only [if_pos present]
          rw [nextRun]
          simp only [bind_tc_ok, spec_ok]
          dsimp [inv]
          refine ⟨⟨by omega, ?_, ?_, by omega⟩, by omega⟩
          · rw [nv, acquisitionPrefix_succ]
            simp only [acquisitionCandidate, if_pos present, min_top_right]
            exact exactMinimum
          · intro prior priorBound
            by_cases earlier : prior < atom.val
            · exact safe prior earlier
            · have equal : prior = atom.val := by omega
              rw [equal]
              simp only [acquisitionCandidate, if_pos present]
              trivial
        · simp only [if_neg present]
          obtain ⟨bit, bitRun, bitValue, insertedBound⟩ := set_bit prepared mask atom maskBound atomBound
          rw [bitRun, bind_tc_ok]
          simp only [lift, bind_tc_ok]
          rw [Intuit.slice_index layout.weights atom 0#usize atomInWeights, bind_tc_ok]
          have insertedWeight := insert_weight prepared mask (mask ||| bit) atom maskBound atomBound bitValue present
          have sumFits : weight.val + (layout.weights.val.getD atom.val 0#usize).val ≤ Usize.max := by
            rw [weightExact, ← insertedWeight]
            exact le_trans (Phase.weightPrefix_le_sum _ _) prepared.weightsFit
          obtain ⟨nextWeight, weightRun, weightValue⟩ := Arithmetic.add_success weight
            (layout.weights.val.getD atom.val 0#usize) sumFits
          rw [weightRun]
          simp only [bind_tc_ok]
          obtain ⟨nextLevel, levelRun, levelValue⟩ := Arithmetic.level nextWeight layout.phase.lo layout.modulus
            prepared.modulusPositive
          rw [levelRun]
          simp only [bind_tc_ok]
          have increasing : sourceLevel.val ≤ nextLevel.val := by
            rw [sourceValue, levelValue, weightValue]
            exact (gc_smul_ceilDiv prepared.modulusPositive).monotone_l (by omega)
          have subSpec := Std.Usize.checked_sub_bv_spec nextLevel sourceLevel
          cases subRun : Std.Usize.checked_sub nextLevel sourceLevel with
          | none => simp only [subRun] at subSpec; omega
          | some cost =>
            simp only [subRun] at subSpec
            have costValue : cost.val = acquisitionCost layout weight.val atom.val := by
              rw [subSpec.2.1, levelValue, sourceValue, weightValue]
              rfl
            dsimp only
            obtain ⟨offset, offsetRun, offsetValue⟩ := Arithmetic.shift residue cost layout.delta
              prepared.deltaPositive residueBound
            rw [offsetRun, bind_tc_ok]
            have offsetExact : offset.val = shifted layout residue.val (acquisitionCost layout weight.val atom.val) := by
              rw [costValue] at offsetValue; exact offsetValue
            have offsetBound : offset.val < layout.delta.val := by
              rw [offsetValue]; exact Nat.mod_lt _ prepared.deltaPositive
            obtain ⟨position, indexRun, positionExact, _⟩ := Access.index prepared node (mask ||| bit) offset
              nodeBound insertedBound offsetBound
            rw [indexRun]
            simp only [bind_tc_ok]
            rw [Access.cutoff_index prepared tables node (mask ||| bit) offset position
              nodeBound insertedBound offsetBound positionExact, bind_tc_ok]
            obtain ⟨lifted, liftRun, liftOutcome⟩ := increase
              (Representation.cutoff layout candidate node.val (mask ||| bit).val offset.val) cost
            rw [liftRun]
            simp only [bind_tc_ok]
            have candidateExact : acquisitionCandidate layout candidate node.val mask.val weight.val residue.val atom.val =
                Arithmetic.decodeCutoff (Representation.cutoff layout candidate node.val (mask ||| bit).val offset.val) +
                  (cost.val : WithTop Nat) := by
              simp only [acquisitionCandidate, if_neg present, bitValue, offsetExact, costValue]
            cases lifted with
            | Err refusal =>
              simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from, bind_tc_ok, spec_ok, AcquisitionOutcome]
              refine ⟨atom.val, atomInWeights, safe, Or.inr ⟨liftOutcome.1, by omega, ?_⟩⟩
              rw [candidateExact]
              exact liftOutcome.2
            | Ok lifted =>
              simp only [bind_tc_ok]
              obtain ⟨minimum, minimumRun, minimumValue⟩ := Arithmetic.minimum accumulator lifted
              rw [minimumRun, bind_tc_ok, nextRun]
              simp only [bind_tc_ok, spec_ok]
              dsimp [inv]
              refine ⟨⟨by omega, ?_, ?_, by omega⟩, by omega⟩
              · rw [nv, acquisitionPrefix_succ, minimumValue, exactMinimum, liftOutcome.1, candidateExact]
              · intro prior priorBound
                by_cases earlier : prior < atom.val
                · exact safe prior earlier
                · have equal : prior = atom.val := by omega
                  rw [equal, candidateExact]
                  exact liftOutcome.2
    · have reached : atom.val = layout.weights.val.length := by scalar_tac
      simp only [if_neg active, spec_ok, AcquisitionOutcome]
      exact ⟨by simpa only [reached] using exactMinimum,
        fun prior priorBound => safe prior (by omega), by omega⟩
  · simp [inv, acquisitionPrefix_zero, Arithmetic.decodeCutoff]

theorem acquisitionCost_decode {layout : symbolic.check.Layout}
    (prepared : Representation.Prepared layout) (mask : Fin (2 ^ layout.formula.atoms.val))
    (atom : Fin layout.formula.atoms.val) (weight : Nat)
    (weightExact : weight = (Representation.cost prepared).sum (Encoding.decodeMask mask))
    (missing : atom ∉ Encoding.decodeMask mask) :
    acquisitionCost layout weight atom.val =
      Minerva.Intuit.SymbolicForcing.acquisitionCost (Representation.menu prepared)
        (Representation.cost prepared) (Representation.phase layout)
        (Encoding.decodeMask mask) (insert atom (Encoding.decodeMask mask)) := by
  have atomInWeights : atom.val < layout.weights.val.length := by
    rw [prepared.weightsLength]; exact atom.isLt
  unfold acquisitionCost Minerva.Intuit.SymbolicForcing.acquisitionCost
  simp only [Minerva.Intuit.SymbolicForcing.level, Minerva.Intuit.WeightedObserver.Principal.boundary,
    Representation.phase]
  rw [(Representation.cost prepared).sum_insert missing]
  rw [← weightExact, ← Representation.modulus_eq prepared]
  simp only [Representation.cost, List.getD_eq_getElem _ _ atomInWeights]
  rw [Nat.add_comm]

theorem acquisitionCandidate_decode {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (node : Fin layout.formula.nodes.val.length) (mask : Fin (2 ^ layout.formula.atoms.val))
    (residue : Minerva.Intuit.SymbolicForcing.Residue (Representation.menu prepared)
      (Representation.menu_nonempty prepared)) (atom : Fin layout.formula.atoms.val)
    (weight : Nat) (weightExact : weight = (Representation.cost prepared).sum (Encoding.decodeMask mask)) :
    acquisitionCandidate layout candidate node.val mask.val weight residue.val atom.val =
      if atom ∈ Encoding.decodeMask mask then ⊤ else
        (Minerva.Intuit.SymbolicForcing.acquisitionCost (Representation.menu prepared)
          (Representation.cost prepared) (Representation.phase layout)
          (Encoding.decodeMask mask) (insert atom (Encoding.decodeMask mask)) : WithTop Nat) +
          Representation.row prepared tables node (insert atom (Encoding.decodeMask mask))
            (Minerva.Intuit.SymbolicForcing.shift (Representation.menu prepared)
              (Representation.menu_nonempty prepared) residue
              (Minerva.Intuit.SymbolicForcing.acquisitionCost (Representation.menu prepared)
                (Representation.cost prepared) (Representation.phase layout)
                (Encoding.decodeMask mask) (insert atom (Encoding.decodeMask mask)))) := by
  by_cases present : atom ∈ Encoding.decodeMask mask
  · have bit : mask.val.testBit atom.val := (Encoding.mem_decodeMask mask atom).mp present
    simp only [acquisitionCandidate, if_pos bit, if_pos present]
  · have bit : ¬mask.val.testBit atom.val := by simpa only [Encoding.mem_decodeMask] using present
    simp only [acquisitionCandidate, if_neg bit, if_neg present]
    rw [← Encoding.decode_setBit mask atom, Representation.row_decode, Encoding.decode_setBit,
      ← acquisitionCost_decode prepared mask atom weight weightExact present]
    change Arithmetic.decodeCutoff (Representation.cutoff layout candidate node.val (mask.val ||| 2 ^ atom.val)
        (shifted layout residue.val (acquisitionCost layout weight atom.val))) +
          (acquisitionCost layout weight atom.val : WithTop Nat) =
      (acquisitionCost layout weight atom.val : WithTop Nat) +
        Arithmetic.decodeCutoff (Representation.cutoff layout candidate node.val (mask.val ||| 2 ^ atom.val)
          (Minerva.Intuit.SymbolicForcing.shift (Representation.menu prepared)
            (Representation.menu_nonempty prepared) residue (acquisitionCost layout weight atom.val)).val)
    have shiftExact : (Minerva.Intuit.SymbolicForcing.shift (Representation.menu prepared)
        (Representation.menu_nonempty prepared) residue (acquisitionCost layout weight atom.val)).val =
        shifted layout residue.val (acquisitionCost layout weight atom.val) := by
      rw [shifted, Representation.delta_eq prepared]; rfl
    rw [shiftExact, add_comm]

theorem acquisitionPrefix_decode {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (node : Fin layout.formula.nodes.val.length) (mask : Fin (2 ^ layout.formula.atoms.val))
    (residue : Minerva.Intuit.SymbolicForcing.Residue (Representation.menu prepared)
      (Representation.menu_nonempty prepared)) (weight : Nat)
    (weightExact : weight = (Representation.cost prepared).sum (Encoding.decodeMask mask)) :
    acquisitionPrefix layout candidate node.val mask.val weight residue.val layout.weights.val.length =
      Minerva.Intuit.SymbolicForcing.acquisitionPredecessor (Representation.menu prepared)
        (Representation.menu_nonempty prepared) (Representation.cost prepared) (Representation.phase layout)
        (Representation.row prepared tables node) (Encoding.decodeMask mask) residue := by
  classical
  rw [acquisitionPrefix, prepared.weightsLength]
  have enumerate : (Finset.univ (α := Fin layout.formula.atoms.val)).inf
      (fun atom => acquisitionCandidate layout candidate node.val mask.val weight residue.val atom.val) =
      (Finset.range layout.formula.atoms.val).inf
        (acquisitionCandidate layout candidate node.val mask.val weight residue.val) :=
    Finset.sup_fin_univ (α := OrderDual (WithTop Nat)) _
  rw [← enumerate]
  simp_rw [acquisitionCandidate_decode prepared tables node mask residue _ weight weightExact]
  unfold Minerva.Intuit.SymbolicForcing.acquisitionPredecessor
  apply le_antisymm
  · apply Finset.le_inf
    intro atom member
    have missing : atom ∉ Encoding.decodeMask mask := (Finset.mem_sdiff.mp member).2
    apply Finset.inf_le_of_le (Finset.mem_univ atom)
    rw [if_neg missing]
    exact le_rfl
  · apply Finset.le_inf
    intro atom _
    by_cases present : atom ∈ Encoding.decodeMask mask
    · simp only [if_pos present]; exact le_top
    · simp only [if_neg present]
      exact Finset.inf_le (by simp [present])

def ImpOutcome (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (left right node mask weight residue : Std.Usize) (budget : error.Budget)
    (result : core.result.Result (symbolic.SymbolicCutoff × error.Budget) error.Refusal) : Prop :=
  match result with
  | .Ok pair => Arithmetic.decodeCutoff pair.1 = min
      (neutralPrefix layout candidate left.val right.val mask.val residue.val layout.delta.val)
      (acquisitionPrefix layout candidate node.val mask.val weight.val residue.val layout.weights.val.length) ∧
      (∀ seed, seed < layout.delta.val →
        Fits (neutralCandidate layout candidate left.val right.val mask.val residue.val seed)) ∧
      (∀ atom, atom < layout.weights.val.length →
        Fits (acquisitionCandidate layout candidate node.val mask.val weight.val residue.val atom)) ∧
      pair.2.remaining.val + layout.delta.val + layout.weights.val.length = budget.remaining.val
  | .Err refusal => NeutralOutcome layout candidate left right mask residue budget (.Err refusal) ∨
      ∃ remaining : error.Budget, remaining.remaining.val + layout.delta.val = budget.remaining.val ∧
        (∀ seed, seed < layout.delta.val →
          Fits (neutralCandidate layout candidate left.val right.val mask.val residue.val seed)) ∧
        AcquisitionOutcome layout candidate node mask weight residue remaining (.Err refusal)

theorem implication {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (left right node mask weight residue : Std.Usize) (budget : error.Budget)
    (leftBound : left.val < layout.formula.nodes.val.length)
    (rightBound : right.val < layout.formula.nodes.val.length)
    (nodeBound : node.val < layout.formula.nodes.val.length)
    (maskBound : mask.val < layout.masks.val) (residueBound : residue.val < layout.delta.val)
    (weightExact : weight.val = Phase.weightPrefix layout.weights mask layout.weights.val.length) :
    ∃ result, symbolic.rows.implication layout candidate (left, right, node) mask weight residue budget = ok result ∧
      ImpOutcome layout candidate left right node mask weight residue budget result := by
  unfold symbolic.rows.implication
  dsimp only [Std.uncurry]
  obtain ⟨neutral, neutralRun, neutralOutcome⟩ := neutral prepared tables left right mask residue budget
    leftBound rightBound maskBound residueBound
  rw [neutralRun]
  simp only [bind_tc_ok]
  cases neutral with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact ⟨_, rfl, Or.inl neutralOutcome⟩
  | Ok neutral =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    obtain ⟨acquisition, acquisitionRun, acquisitionOutcome⟩ := acquisition prepared tables node mask weight residue
      neutral.2 nodeBound maskBound residueBound weightExact
    rw [acquisitionRun]
    simp only [bind_tc_ok]
    cases acquisition with
    | Err refusal =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      exact ⟨_, rfl, Or.inr ⟨neutral.2, neutralOutcome.2.2, neutralOutcome.2.1, acquisitionOutcome⟩⟩
    | Ok acquisition =>
      simp only [bind_tc_ok]
      obtain ⟨result, resultRun, resultValue⟩ := Arithmetic.minimum neutral.1 acquisition.1
      rw [resultRun, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      refine ⟨?_, neutralOutcome.2.1, acquisitionOutcome.2.1, ?_⟩
      · rw [resultValue, neutralOutcome.1, acquisitionOutcome.1]
      · change acquisition.2.remaining.val + layout.delta.val + layout.weights.val.length = budget.remaining.val
        have neutralAccount : neutral.2.remaining.val + layout.delta.val = budget.remaining.val := neutralOutcome.2.2
        have acquisitionAccount : acquisition.2.remaining.val + layout.weights.val.length = neutral.2.remaining.val :=
          acquisitionOutcome.2.2
        omega

end Minerva.Verification.Intuit.SymbolicForcing.Predecessors

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.Fits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.Fits

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.shifted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.shifted

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.seedLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.seedLift

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.SeedOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.SeedOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.seed_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.seed_lift

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.neutralCandidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.neutralCandidate

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.neutralPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.neutralPrefix

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.neutralPrefix_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.neutralPrefix_zero

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.neutralPrefix_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.neutralPrefix_succ

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.NeutralOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.NeutralOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.neutral

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.seedLift_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.seedLift_decode

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.neutralCandidate_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.neutralCandidate_decode

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.neutralPrefix_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.neutralPrefix_decode

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.set_bit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.set_bit

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.insert_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.insert_weight

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.acquisitionCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.acquisitionCost

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.acquisitionCandidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.acquisitionCandidate

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.acquisitionPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.acquisitionPrefix

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.acquisitionPrefix_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.acquisitionPrefix_zero

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.acquisitionPrefix_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.acquisitionPrefix_succ

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.AcquisitionOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.AcquisitionOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.IncreaseOutcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.IncreaseOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.increase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.increase

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.acquisition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.acquisition

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.acquisitionCost_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.acquisitionCost_decode

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.acquisitionCandidate_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.acquisitionCandidate_decode

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.acquisitionPrefix_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.acquisitionPrefix_decode

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.ImpOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.ImpOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Predecessors.implication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Predecessors.implication
