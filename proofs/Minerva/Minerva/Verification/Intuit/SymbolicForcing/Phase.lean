import Minerva.Verification.Intuit.SymbolicForcing.Arithmetic
import Intuit.Memory
import Minerva.Verification.Intuit.SymbolicForcing.Representation

/-! Total charged scans for native mask weights and phase homogeneity. -/

namespace Minerva.Verification.Intuit.SymbolicForcing.Phase

open Aeneas Aeneas.Std Result ControlFlow WP intuit

def weightPrefix (weights : Slice Std.Usize) (mask : Std.Usize) (stop : Nat) : Nat :=
  ∑ atom ∈ Finset.range stop,
    if mask.val.testBit atom then (weights.val.getD atom 0#usize).val else 0

theorem weightPrefix_zero (weights : Slice Std.Usize) (mask : Std.Usize) :
    weightPrefix weights mask 0 = 0 := by simp [weightPrefix]

theorem weightPrefix_succ (weights : Slice Std.Usize) (mask : Std.Usize) (stop : Nat) :
    weightPrefix weights mask (stop + 1) = weightPrefix weights mask stop +
      if mask.val.testBit stop then (weights.val.getD stop 0#usize).val else 0 :=
  Finset.sum_range_succ _ _

theorem weightPrefix_mono (weights : Slice Std.Usize) (mask : Std.Usize)
    {first last : Nat} (below : first ≤ last) :
    weightPrefix weights mask first ≤ weightPrefix weights mask last :=
  Finset.sum_le_sum_of_subset (Finset.range_mono below)

theorem weightPrefix_le_sum (weights : Slice Std.Usize) (mask : Std.Usize) :
    weightPrefix weights mask weights.val.length ≤
      (weights.val.map (fun value => value.val)).sum := by
  unfold weightPrefix
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑ atom : Fin weights.val.length, (weights.val[atom.val]).val := by
      apply Finset.sum_le_sum
      intro atom _
      rw [List.getD_eq_getElem _ _ atom.isLt]
      split <;> omega
    _ = _ := by
      rw [← List.sum_ofFn]
      change (List.ofFn ((fun value : Std.Usize => value.val) ∘
        fun atom : Fin weights.val.length => weights.val[atom.val])).sum = _
      rw [← List.map_ofFn, List.ofFn_getElem]

def WeightOutcome (weights : Slice Std.Usize) (mask : Std.Usize) (budget : error.Budget)
    (result : core.result.Result (Std.Usize × error.Budget) error.Refusal) : Prop :=
  match result with
  | .Err refusal => refusal = Intuit.workRefusal ∧ budget.remaining.val < weights.val.length
  | .Ok pair => pair.1.val = weightPrefix weights mask weights.val.length ∧
      pair.2.remaining.val + weights.val.length = budget.remaining.val

theorem weight (weights : Slice Std.Usize) (mask : Std.Usize) (budget : error.Budget)
    (width : weights.val.length < Usize.numBits)
    (fits : weightPrefix weights mask weights.val.length ≤ Usize.max) :
    ∃ result, symbolic.arithmetic.weight weights mask budget = ok result ∧
      WeightOutcome weights mask budget result := by
  let inv := fun state : error.Budget × Std.Usize × Std.Usize =>
    state.2.2.val ≤ weights.val.length ∧
      state.2.1.val = weightPrefix weights mask state.2.2.val ∧
      state.1.remaining.val + state.2.2.val = budget.remaining.val
  unfold symbolic.arithmetic.weight symbolic.arithmetic.weight_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv)
    (measure := fun state => weights.val.length - state.2.2.val)
  · rintro ⟨current, sum, atom⟩ ⟨bound, exactSum, account⟩
    dsimp at bound exactSum account ⊢
    rw [symbolic.arithmetic.weight_loop.body]
    by_cases active : atom < Slice.len weights
    · have atomBound : atom.val < weights.val.length := by scalar_tac
      simp only [if_pos active]
      obtain ⟨spent, spentRun, spentOutcome⟩ := Intuit.spend current
      rw [spentRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok, WeightOutcome]
        exact ⟨spentOutcome.1, by omega⟩
      | Ok remaining =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        rw [Arithmetic.contains mask atom (by omega)]
        simp only [bind_tc_ok]
        have incrementFits : atom.val + 1 ≤ Usize.max := by
          have lengthFits := Slice.length_ineq weights
          omega
        obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := atom) (y := 1#usize) (by scalar_tac))
        have nv : next.val = atom.val + 1 := by simpa using nextValue
        by_cases selected : mask.val.testBit atom.val
        · simp only [selected, ite_true]
          rw [Intuit.slice_index weights atom 0#usize atomBound, bind_tc_ok]
          have prefixStep := weightPrefix_succ weights mask atom.val
          rw [if_pos selected] at prefixStep
          have smaller := weightPrefix_mono weights mask (show atom.val + 1 ≤ weights.val.length by omega)
          obtain ⟨total, totalRun, totalValue⟩ := Arithmetic.add_success sum
            (weights.val.getD atom.val 0#usize) (by omega)
          rw [totalRun]
          simp only [bind_tc_ok]
          rw [nextRun]
          simp only [bind_tc_ok, spec_ok]
          dsimp [inv]
          refine ⟨⟨by omega, ?_, by omega⟩, by omega⟩
          rw [nv, prefixStep]
          omega
        · simp only [selected, Bool.false_eq_true, ite_false]
          rw [nextRun]
          simp only [bind_tc_ok, spec_ok]
          dsimp [inv]
          refine ⟨⟨by omega, ?_, by omega⟩, by omega⟩
          rw [nv, weightPrefix_succ, if_neg selected, Nat.add_zero]
          exact exactSum
    · have endReached : atom.val = weights.val.length := by scalar_tac
      simp only [if_neg active, spec_ok, WeightOutcome]
      exact ⟨by simpa only [endReached] using exactSum, by omega⟩
  · simp [inv, weightPrefix_zero]

theorem weight_success_iff (weights : Slice Std.Usize) (mask : Std.Usize) (budget : error.Budget)
    (width : weights.val.length < Usize.numBits)
    (fits : weightPrefix weights mask weights.val.length ≤ Usize.max) :
    (∃ pair, symbolic.arithmetic.weight weights mask budget = ok (.Ok pair)) ↔
      weights.val.length ≤ budget.remaining.val := by
  obtain ⟨result, run, outcome⟩ := weight weights mask budget width fits
  cases result with
  | Err refusal =>
    simp only [WeightOutcome] at outcome
    constructor
    · rintro ⟨pair, accepted⟩
      rw [run] at accepted
      cases accepted
    · intro enough
      omega
  | Ok pair =>
    simp only [WeightOutcome] at outcome
    exact ⟨fun _ => by omega, fun _ => ⟨pair, run⟩⟩

def sameLevel (weights : Slice Std.Usize) (phase : symbolic.SymbolicPhase)
    (modulus mask : Std.Usize) : Prop :=
  (weightPrefix weights mask weights.val.length - phase.lo.val) ⌈/⌉ modulus.val =
    (weightPrefix weights mask weights.val.length - (phase.hi.val - 1)) ⌈/⌉ modulus.val

def MaskOutcome (weights : Slice Std.Usize) (phase : symbolic.SymbolicPhase)
    (modulus masks : Std.Usize) (budget : error.Budget)
    (result : core.result.Result error.Budget symbolic.error.SymbolicError) : Prop :=
  match result with
  | .Ok remaining =>
      (∀ mask : Std.Usize, mask.val < masks.val → sameLevel weights phase modulus mask) ∧
      remaining.remaining.val + masks.val * (1 + weights.val.length) = budget.remaining.val
  | .Err failure => ∃ mask : Std.Usize, mask.val < masks.val ∧
      (∀ prior : Std.Usize, prior.val < mask.val → sameLevel weights phase modulus prior) ∧
      mask.val * (1 + weights.val.length) ≤ budget.remaining.val ∧
      ((failure = .Refused Intuit.workRefusal ∧
          budget.remaining.val < (mask.val + 1) * (1 + weights.val.length)) ∨
        ∃ lower upper : Std.Usize, failure = .Rejected (.PhaseLevel mask lower upper) ∧
          lower.val = (weightPrefix weights mask weights.val.length - phase.lo.val) ⌈/⌉ modulus.val ∧
          upper.val = (weightPrefix weights mask weights.val.length - (phase.hi.val - 1)) ⌈/⌉ modulus.val ∧
          lower ≠ upper ∧ (mask.val + 1) * (1 + weights.val.length) ≤ budget.remaining.val)

theorem masks (weights : Slice Std.Usize) (phase : symbolic.SymbolicPhase)
    (modulus count : Std.Usize) (budget : error.Budget)
    (width : weights.val.length < Usize.numBits)
    (fits : (weights.val.map (fun value => value.val)).sum ≤ Usize.max)
    (positive : 0 < modulus.val) (interval : phase.lo.val < phase.hi.val) :
    ∃ result, symbolic.check.phase_masks_loop weights phase modulus count budget 0#usize = ok result ∧
      MaskOutcome weights phase modulus count budget result := by
  let inv := fun state : error.Budget × Std.Usize =>
    state.2.val ≤ count.val ∧
      (∀ prior : Std.Usize, prior.val < state.2.val → sameLevel weights phase modulus prior) ∧
      state.1.remaining.val + state.2.val * (1 + weights.val.length) = budget.remaining.val
  unfold symbolic.check.phase_masks_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => count.val - state.2.val)
  · rintro ⟨current, mask⟩ ⟨bound, checked, account⟩
    dsimp at bound checked account ⊢
    rw [symbolic.check.phase_masks_loop.body]
    by_cases active : mask < count
    · have maskBound : mask.val < count.val := by scalar_tac
      simp only [if_pos active]
      obtain ⟨spent, spentRun, spentOutcome⟩ := Intuit.spend current
      rw [spentRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          bind_tc_ok, MaskOutcome]
        refine ⟨mask, maskBound, checked, by omega, Or.inl ⟨?_, ?_⟩⟩
        · rw [spentOutcome.1]
        · rw [Nat.add_mul]
          omega
      | Ok remaining =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        obtain ⟨weighted, weightRun, weightOutcome⟩ := weight weights mask remaining width
          ((weightPrefix_le_sum weights mask).trans fits)
        rw [weightRun]
        simp only [bind_tc_ok]
        cases weighted with
        | Err refusal =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            bind_tc_ok, MaskOutcome]
          simp only [WeightOutcome] at weightOutcome
          refine ⟨mask, maskBound, checked, by omega, Or.inl ⟨?_, ?_⟩⟩
          · rw [weightOutcome.1]
          · rw [Nat.add_mul]
            omega
        | Ok pair =>
          rcases pair with ⟨weightValue, rest⟩
          simp only [WeightOutcome] at weightOutcome
          simp only [bind_tc_ok]
          dsimp only [Std.uncurry]
          obtain ⟨lower, lowerRun, lowerValue⟩ := Arithmetic.level weightValue phase.lo modulus positive
          rw [lowerRun]
          simp only [bind_tc_ok]
          obtain ⟨last, lastRun, lastValue⟩ := spec_imp_exists
            (Std.Usize.sub_spec (x := phase.hi) (y := 1#usize) (by scalar_tac))
          have lastExact : last.val = phase.hi.val - 1 := by simpa using lastValue.1
          rw [lastRun]
          simp only [bind_tc_ok]
          obtain ⟨upper, upperRun, upperValue⟩ := Arithmetic.level weightValue last modulus positive
          rw [upperRun]
          simp only [bind_tc_ok, bne_iff_ne]
          by_cases mismatch : lower ≠ upper
          · simp only [if_pos mismatch, spec_ok, MaskOutcome]
            refine ⟨mask, maskBound, checked, by omega, Or.inr ⟨lower, upper, rfl, ?_, ?_, mismatch, ?_⟩⟩
            · simpa only [weightOutcome.1] using lowerValue
            · simpa only [weightOutcome.1, lastExact] using upperValue
            · rw [Nat.add_mul]
              omega
          · simp only [if_neg mismatch]
            obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := mask) (y := 1#usize) (by scalar_tac))
            have nextExact : next.val = mask.val + 1 := by simpa using nextValue
            rw [nextRun]
            simp only [bind_tc_ok, spec_ok]
            dsimp [inv]
            refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
            · intro prior priorBound
              by_cases earlier : prior.val < mask.val
              · exact checked prior earlier
              · have equal : prior = mask := UScalar.eq_of_val_eq (by omega)
                rw [equal]
                unfold sameLevel
                rw [← weightOutcome.1, ← lastExact, ← lowerValue, ← upperValue]
                exact congrArg UScalar.val (not_ne_iff.mp mismatch)
            · rw [nextExact, Nat.add_mul]
              omega
    · have reached : mask.val = count.val := by scalar_tac
      simp only [if_neg active, spec_ok, MaskOutcome]
      exact ⟨fun prior priorBound => checked prior (by omega), by simpa only [reached] using account⟩
  · simp [inv]

theorem weightPrefix_cost {layout : symbolic.check.Layout}
    (prepared : Representation.Prepared layout) (mask : Std.Usize)
    (inside : mask.val < layout.masks.val) :
    weightPrefix layout.weights mask layout.weights.val.length =
      (Representation.cost prepared).sum (Encoding.decodeMask
        ⟨mask.val, by rw [← prepared.masksEq]; exact inside⟩) := by
  rw [Encoding.cost_sum_decode]
  unfold weightPrefix
  rw [prepared.weightsLength, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro atom _
  have atomBound : atom.val < layout.weights.val.length := by
    rw [prepared.weightsLength]
    exact atom.isLt
  simp only [Representation.cost, List.getD_eq_getElem _ _ atomBound]

theorem mask_valid {layout : symbolic.check.Layout}
    (prepared : Representation.Prepared layout)
    (interval : layout.phase.lo.val < layout.phase.hi.val ∧
      layout.phase.hi.val ≤ layout.modulus.val)
    (checked : ∀ mask : Std.Usize, mask.val < layout.masks.val →
      sameLevel layout.weights layout.phase layout.modulus mask) :
    (Representation.phase layout).Valid (Representation.cost prepared)
      (Representation.menu prepared) := by
  refine ⟨interval.1, ?_, ?_⟩
  · simpa only [Representation.phase, ← Representation.modulus_eq prepared] using interval.2
  · intro atoms
    let encoded := Encoding.encodeMask atoms
    have countBound : layout.masks.val ≤ Usize.max := by scalar_tac
    have indexBound : encoded.val < layout.masks.val := by
      rw [prepared.masksEq]
      exact encoded.isLt
    let word := Std.Usize.ofNatCore encoded.val (by scalar_tac)
    have wordValue : word.val = encoded.val := by rfl
    have wordBound : word.val < layout.masks.val := by omega
    have same := checked word wordBound
    have weightValue := weightPrefix_cost prepared word wordBound
    have masksEqual : (⟨word.val, by rw [← prepared.masksEq]; exact wordBound⟩ :
        Fin (2 ^ layout.formula.atoms.val)) = encoded := by
      apply Fin.ext
      exact wordValue
    rw [masksEqual, Encoding.decode_encode] at weightValue
    simpa only [sameLevel, weightValue, Representation.phase,
      Representation.modulus_eq prepared, Minerva.Intuit.SymbolicForcing.level,
      Minerva.Intuit.WeightedObserver.Principal.boundary] using same

def Outcome {layout : symbolic.check.Layout} (prepared : Representation.Prepared layout)
    (budget : error.Budget)
    (result : core.result.Result error.Budget symbolic.error.SymbolicError) : Prop :=
  match result with
  | .Ok remaining =>
      (Representation.phase layout).Valid (Representation.cost prepared)
        (Representation.menu prepared) ∧
      remaining.remaining.val + layout.masks.val * (1 + layout.weights.val.length) = budget.remaining.val
  | .Err failure =>
      (failure = .Rejected (.PhaseInterval layout.phase.lo layout.phase.hi layout.modulus) ∧
        (layout.phase.hi.val ≤ layout.phase.lo.val ∨ layout.modulus.val < layout.phase.hi.val)) ∨
      (layout.phase.lo.val < layout.phase.hi.val ∧ layout.phase.hi.val ≤ layout.modulus.val ∧
        MaskOutcome layout.weights layout.phase layout.modulus layout.masks budget (.Err failure))

theorem phase {layout : symbolic.check.Layout} (prepared : Representation.Prepared layout)
    (budget : error.Budget) :
    ∃ result, symbolic.check.phase layout budget = ok result ∧ Outcome prepared budget result := by
  rw [symbolic.check.phase]
  by_cases badOrder : layout.phase.lo >= layout.phase.hi
  · simp only [if_pos badOrder]
    exact ⟨_, rfl, Or.inl ⟨rfl, Or.inl (by scalar_tac)⟩⟩
  · simp only [if_neg badOrder]
    by_cases badBound : layout.phase.hi > layout.modulus
    · simp only [if_pos badBound]
      exact ⟨_, rfl, Or.inl ⟨rfl, Or.inr (by scalar_tac)⟩⟩
    · simp only [if_neg badBound]
      have interval : layout.phase.lo.val < layout.phase.hi.val ∧
          layout.phase.hi.val ≤ layout.modulus.val := by scalar_tac
      obtain ⟨result, run, outcome⟩ := masks layout.weights layout.phase layout.modulus layout.masks budget
        (by rw [prepared.weightsLength]; exact Intuit.Dense.Access.power_width _ prepared.masksEq)
        prepared.weightsFit prepared.modulusPositive interval.1
      refine ⟨result, run, ?_⟩
      cases result with
      | Err failure => exact Or.inr ⟨interval.1, interval.2, outcome⟩
      | Ok remaining => exact ⟨mask_valid prepared interval outcome.1, outcome.2⟩

namespace Trace

inductive Prefix {State Return : Type} (body : State → Result (ControlFlow State Return))
    (initial : State) : State → Prop where
  | initial : Prefix body initial initial
  | next {current following : State} : Prefix body initial current →
      body current = ok (cont following) → Prefix body initial following

def Complete {State Return : Type} (body : State → Result (ControlFlow State Return))
    (initial : State) (returned : Return) : Prop :=
  ∃ final, Prefix body initial final ∧ body final = ok (done returned)

/-- The trace contains only actual normal native transitions in evaluation order. -/
theorem total {State Return : Type} (body : State → Result (ControlFlow State Return))
    (initial : State) (inv : State → Prop) (measure : State → Nat) (post : Return → Prop)
    (initialValid : inv initial)
    (step : ∀ current, inv current → ∃ result, body current = ok result ∧
      match result with
      | .done returned => post returned
      | .cont following => inv following ∧ measure following < measure current) :
    ∃ returned, loop body initial = ok returned ∧ post returned ∧ Complete body initial returned := by
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun current => inv current ∧ Prefix body initial current) (measure := measure)
  · intro current valid
    obtain ⟨result, run, checked⟩ := step current valid.1
    rw [run]
    simp only [spec_ok]
    cases result with
    | done returned => exact ⟨checked, current, valid.2, run⟩
    | cont following => exact ⟨⟨checked.1, Prefix.next valid.2 run⟩, checked.2⟩
  · exact ⟨initialValid, Prefix.initial⟩

end Trace

end Minerva.Verification.Intuit.SymbolicForcing.Phase

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Phase.weightPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Phase.weightPrefix

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Phase.weightPrefix_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Phase.weightPrefix_zero

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Phase.weightPrefix_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Phase.weightPrefix_succ

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Phase.weightPrefix_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Phase.weightPrefix_mono

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Phase.weightPrefix_le_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Phase.weightPrefix_le_sum

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Phase.WeightOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Phase.WeightOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Phase.weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Phase.weight

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Phase.weight_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Phase.weight_success_iff

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Phase.sameLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Phase.sameLevel

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Phase.MaskOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Phase.MaskOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Phase.masks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Phase.masks

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Phase.weightPrefix_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Phase.weightPrefix_cost

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Phase.mask_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Phase.mask_valid

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Phase.Outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Phase.Outcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Phase.phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Phase.phase

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Phase.Trace.total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Phase.Trace.total

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Phase.Trace.Prefix' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Phase.Trace.Prefix

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Phase.Trace.Complete' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Phase.Trace.Complete
