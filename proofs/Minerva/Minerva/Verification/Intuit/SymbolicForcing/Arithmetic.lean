import Minerva.Verification.Intuit.SymbolicForcing.Encoding
import Minerva.Intuit.SymbolicForcing.Cutoffs

/-! Scalar correspondence for the accepted canonical capture. Arithmetic
overflow is a refusal; only the explicit cutoff tag denotes infinity. -/

namespace Minerva.Verification.Intuit.SymbolicForcing.Arithmetic

open Aeneas Aeneas.Std Result WP intuit

abbrev Cutoff := symbolic.SymbolicCutoff

def decodeCutoff : Cutoff → WithTop Nat
  | .Finite value => (value.val : WithTop Nat)
  | .Infinity => ⊤

theorem decodeCutoff_injective : Function.Injective decodeCutoff := by
  intro left right equal
  cases left with
  | Infinity =>
    cases right with
    | Infinity => rfl
    | Finite right => simp [decodeCutoff] at equal
  | Finite left =>
    cases right with
    | Infinity => simp [decodeCutoff] at equal
    | Finite right =>
      simp only [decodeCutoff, Nat.cast_inj] at equal
      exact congrArg symbolic.SymbolicCutoff.Finite (UScalar.eq_of_val_eq equal)

def AddOutcome (left right : Std.Usize)
    (result : core.result.Result Std.Usize error.Refusal) : Prop :=
  match result with
  | .Err refusal => refusal = .Overflow ∧ Usize.max < left.val + right.val
  | .Ok value => value.val = left.val + right.val

theorem add (left right : Std.Usize) :
    ∃ result, symbolic.arithmetic.add left right = ok result ∧ AddOutcome left right result := by
  rw [symbolic.arithmetic.add]
  have specification := Std.Usize.checked_add_bv_spec left right
  cases run : Std.Usize.checked_add left right with
  | none =>
    simp only [run] at specification
    simp only [lift, bind_tc_ok]
    exact ⟨_, rfl, rfl, specification⟩
  | some value =>
    simp only [run] at specification
    simp only [lift, bind_tc_ok]
    exact ⟨_, rfl, specification.2.1⟩

theorem add_success (left right : Std.Usize) (fits : left.val + right.val ≤ Usize.max) :
    ∃ value, symbolic.arithmetic.add left right = ok (.Ok value) ∧
      value.val = left.val + right.val := by
  obtain ⟨result, run, outcome⟩ := add left right
  cases result with
  | Err refusal => exact False.elim (by simp only [AddOutcome] at outcome; omega)
  | Ok value => exact ⟨value, run, outcome⟩

theorem add_refusal_iff (left right : Std.Usize) (refusal : error.Refusal) :
    symbolic.arithmetic.add left right = ok (.Err refusal) ↔
      refusal = .Overflow ∧ Usize.max < left.val + right.val := by
  obtain ⟨result, run, outcome⟩ := add left right
  cases result with
  | Err rejected =>
    simp only [AddOutcome] at outcome
    rw [run]
    constructor
    · intro equal; cases equal; exact outcome
    · rintro ⟨equal, _⟩; rw [equal, outcome.1]
  | Ok value =>
    simp only [AddOutcome] at outcome
    rw [run]
    constructor
    · intro equal; cases equal
    · rintro ⟨_, overflow⟩
      have bound : value.val ≤ Usize.max := by scalar_tac
      omega

theorem less (left right : Cutoff) :
    symbolic.arithmetic.less left right = ok (decide (decodeCutoff left < decodeCutoff right)) := by
  cases left <;> cases right <;> simp [symbolic.arithmetic.less, decodeCutoff]

theorem minimum (left right : Cutoff) :
    ∃ result, symbolic.arithmetic.minimum left right = ok result ∧
      decodeCutoff result = min (decodeCutoff left) (decodeCutoff right) := by
  rw [symbolic.arithmetic.minimum, less]
  simp only [bind_tc_ok]
  by_cases smaller : decodeCutoff left < decodeCutoff right
  · simp only [smaller, decide_true, ite_true]
    exact ⟨left, rfl, (min_eq_left (le_of_lt smaller)).symm⟩
  · simp only [smaller, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨right, rfl, (min_eq_right (le_of_not_gt smaller)).symm⟩

theorem maximum (left right : Cutoff) :
    ∃ result, symbolic.arithmetic.maximum left right = ok result ∧
      decodeCutoff result = max (decodeCutoff left) (decodeCutoff right) := by
  rw [symbolic.arithmetic.maximum, less]
  simp only [bind_tc_ok]
  by_cases smaller : decodeCutoff left < decodeCutoff right
  · simp only [smaller, decide_true, ite_true]
    exact ⟨right, rfl, (max_eq_right (le_of_lt smaller)).symm⟩
  · simp only [smaller, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨left, rfl, (max_eq_left (le_of_not_gt smaller)).symm⟩

def IncreaseOutcome (cutoff : Cutoff) (cost : Std.Usize)
    (result : core.result.Result Cutoff error.Refusal) : Prop :=
  match result with
  | .Err refusal => refusal = .Overflow ∧
      ∃ value, cutoff = .Finite value ∧ Usize.max < value.val + cost.val
  | .Ok value => decodeCutoff value = decodeCutoff cutoff + (cost.val : WithTop Nat)

theorem increase (cutoff : Cutoff) (cost : Std.Usize) :
    ∃ result, symbolic.arithmetic.increase cutoff cost = ok result ∧
      IncreaseOutcome cutoff cost result := by
  cases cutoff with
  | Infinity =>
    exact ⟨_, rfl, by simp [IncreaseOutcome, decodeCutoff]⟩
  | Finite value =>
    rw [symbolic.arithmetic.increase]
    obtain ⟨result, run, outcome⟩ := add value cost
    rw [run]
    simp only [bind_tc_ok]
    cases result with
    | Err refusal =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
      exact ⟨_, rfl, outcome.1, value, rfl, outcome.2⟩
    | Ok sum =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      refine ⟨_, rfl, ?_⟩
      change (sum.val : WithTop Nat) = (value.val : WithTop Nat) + (cost.val : WithTop Nat)
      norm_cast

theorem increase_refusal_iff (cutoff : Cutoff) (cost : Std.Usize) (refusal : error.Refusal) :
    symbolic.arithmetic.increase cutoff cost = ok (.Err refusal) ↔
      refusal = .Overflow ∧
        ∃ value, cutoff = .Finite value ∧ Usize.max < value.val + cost.val := by
  cases cutoff with
  | Infinity => simp [symbolic.arithmetic.increase]
  | Finite value =>
    rw [symbolic.arithmetic.increase]
    obtain ⟨result, run, outcome⟩ := add value cost
    rw [run]
    simp only [bind_tc_ok]
    cases result with
    | Err rejected =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, AddOutcome] at *
      simp [outcome.1, outcome.2, eq_comm]
    | Ok sum =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, AddOutcome] at *
      have bound : sum.val ≤ Usize.max := by scalar_tac
      simp [show ¬Usize.max < value.val + cost.val by omega]

theorem increase_finite_success (value cost : Std.Usize)
    (fits : value.val + cost.val ≤ Usize.max) :
    ∃ sum, symbolic.arithmetic.increase (.Finite value) cost = ok (.Ok (.Finite sum)) ∧
      sum.val = value.val + cost.val := by
  obtain ⟨sum, run, exactValue⟩ := add_success value cost fits
  refine ⟨sum, ?_, exactValue⟩
  simp only [symbolic.arithmetic.increase, run, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem increase_infinity (cost : Std.Usize) :
    symbolic.arithmetic.increase .Infinity cost = ok (.Ok .Infinity) := rfl

theorem contains_dense (mask atom : Std.Usize) :
    symbolic.arithmetic.contains mask atom = dense.access.bit mask atom := rfl

theorem contains (mask atom : Std.Usize) (inside : atom.val < Usize.numBits) :
    symbolic.arithmetic.contains mask atom = ok (mask.val.testBit atom.val) := by
  rw [contains_dense]
  exact Intuit.Dense.Access.bit mask atom inside

theorem contains_decode {m : Nat} (count mask atom : Std.Usize)
    (exactCount : count.val = 2 ^ m) (maskBound : mask.val < count.val)
    (atomBound : atom.val < m) :
    symbolic.arithmetic.contains mask atom = ok
      (decide ((⟨atom.val, atomBound⟩ : Fin m) ∈
        Encoding.decodeMask ⟨mask.val, lt_of_lt_of_eq maskBound exactCount⟩)) := by
  rw [contains_dense]
  exact Encoding.machine_bit_decode count mask atom exactCount maskBound atomBound

theorem residue_add (left right modulus : Std.Usize) (_positive : 0 < modulus.val)
    (leftBound : left.val < modulus.val) (rightBound : right.val < modulus.val) :
    ∃ value, symbolic.arithmetic.residue_add left right modulus = ok value ∧
      value.val = (left.val + right.val) % modulus.val := by
  obtain ⟨gap, gapRun, gapValue⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := modulus) (y := right) (by omega))
  have gapExact : gap.val = modulus.val - right.val := gapValue.1
  rw [symbolic.arithmetic.residue_add, gapRun]
  simp only [bind_tc_ok]
  by_cases wraps : left >= gap
  · simp only [wraps, ite_true]
    obtain ⟨value, run, valueExact⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := left) (y := gap) (by scalar_tac))
    refine ⟨value, run, ?_⟩
    have subtract : value.val = left.val + right.val - modulus.val := by
      have same : value.val = left.val - gap.val := valueExact.1
      scalar_tac
    have enough : modulus.val ≤ left.val + right.val := by scalar_tac
    have below : left.val + right.val - modulus.val < modulus.val := by omega
    rw [subtract]
    calc
      left.val + right.val - modulus.val =
          (left.val + right.val - modulus.val) % modulus.val := (Nat.mod_eq_of_lt below).symm
      _ = (left.val + right.val - modulus.val + modulus.val) % modulus.val :=
        (Nat.add_mod_right _ _).symm
      _ = (left.val + right.val) % modulus.val := by rw [Nat.sub_add_cancel enough]
  · simp only [wraps, ite_false]
    have below : left.val + right.val < modulus.val := by scalar_tac
    obtain ⟨value, run, valueExact⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := left) (y := right) (by scalar_tac))
    exact ⟨value, run, valueExact.trans (Nat.mod_eq_of_lt below).symm⟩

theorem shift (residue cost modulus : Std.Usize) (positive : 0 < modulus.val)
    (residueBound : residue.val < modulus.val) :
    ∃ value, symbolic.arithmetic.shift residue cost modulus = ok value ∧
      value.val = (residue.val + modulus.val - cost.val % modulus.val) % modulus.val := by
  obtain ⟨costResidue, residueRun, residueValue⟩ := spec_imp_exists
    (Std.Usize.rem_spec cost (by omega : modulus.val ≠ 0))
  have costBound : costResidue.val < modulus.val := by
    rw [residueValue]
    exact Nat.mod_lt cost.val positive
  rw [symbolic.arithmetic.shift, residueRun]
  simp only [bind_tc_ok]
  by_cases above : residue >= costResidue
  · simp only [above, ite_true]
    obtain ⟨value, run, valueExact⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := residue) (y := costResidue) (by scalar_tac))
    refine ⟨value, run, ?_⟩
    have eq : residue.val + modulus.val - cost.val % modulus.val =
        (residue.val - costResidue.val) + modulus.val := by scalar_tac
    rw [eq, Nat.add_mod_right, Nat.mod_eq_of_lt (show residue.val - costResidue.val < modulus.val by omega)]
    exact valueExact.1
  · simp only [above, ite_false]
    obtain ⟨gap, gapRun, gapValue⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := costResidue) (y := residue) (by scalar_tac))
    rw [gapRun]
    simp only [bind_tc_ok]
    obtain ⟨value, run, valueExact⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := modulus) (y := gap) (by scalar_tac))
    refine ⟨value, run, ?_⟩
    have eq : value.val = residue.val + modulus.val - cost.val % modulus.val := by scalar_tac
    have below : residue.val + modulus.val - cost.val % modulus.val < modulus.val := by scalar_tac
    rw [Nat.mod_eq_of_lt below]
    exact eq

private theorem ceilDiv_quotient (n q : Nat) (positive : 0 < q) :
    n ⌈/⌉ q = n / q + if n % q = 0 then 0 else 1 := by
  have remainder := Nat.mod_lt n positive
  have account := Nat.div_add_mod n q
  have affordable : n ≤ q * (n ⌈/⌉ q) :=
    (ceilDiv_le_iff_le_mul positive).mp le_rfl
  by_cases zero : n % q = 0
  · rw [if_pos zero, Nat.add_zero]
    apply le_antisymm
    · apply (ceilDiv_le_iff_le_mul positive).mpr
      omega
    · by_contra smaller
      have less : n ⌈/⌉ q < n / q := by omega
      have product := Nat.mul_lt_mul_of_pos_left less positive
      omega
  · rw [if_neg zero]
    apply le_antisymm
    · apply (ceilDiv_le_iff_le_mul positive).mpr
      rw [Nat.mul_add, Nat.mul_one]
      omega
    · by_contra smaller
      have less : n ⌈/⌉ q ≤ n / q := by omega
      have product := Nat.mul_le_mul_left q less
      omega

theorem level (weight phase modulus : Std.Usize) (positive : 0 < modulus.val) :
    ∃ value, symbolic.arithmetic.level weight phase modulus = ok (.Ok value) ∧
      value.val = (weight.val - phase.val) ⌈/⌉ modulus.val := by
  have gap : ∃ gap : Std.Usize,
      (if weight > phase then weight - phase else ok 0#usize) = ok gap ∧
        gap.val = weight.val - phase.val := by
    by_cases greater : weight > phase
    · rw [if_pos greater]
      obtain ⟨value, run, exactValue⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := weight) (y := phase) (by scalar_tac))
      exact ⟨value, run, exactValue.1⟩
    · rw [if_neg greater]
      exact ⟨0#usize, rfl, by scalar_tac⟩
  obtain ⟨gap, gapRun, gapValue⟩ := gap
  obtain ⟨quotient, quotientRun, quotientValue⟩ := spec_imp_exists
    (Std.Usize.div_spec gap (by omega : modulus.val ≠ 0))
  obtain ⟨remainder, remainderRun, remainderValue⟩ := spec_imp_exists
    (Std.Usize.rem_spec gap (by omega : modulus.val ≠ 0))
  rw [symbolic.arithmetic.level, gapRun, bind_tc_ok, quotientRun, bind_tc_ok,
    remainderRun, bind_tc_ok]
  by_cases zero : remainder = 0#usize
  · rw [if_pos zero]
    refine ⟨quotient, rfl, ?_⟩
    rw [ceilDiv_quotient _ _ positive, ← gapValue]
    have zeroValue : gap.val % modulus.val = 0 := by scalar_tac
    simp only [zeroValue, ite_true, Nat.add_zero]
    exact quotientValue
  · rw [if_neg zero]
    have remainderPositive : 0 < gap.val % modulus.val := by scalar_tac
    have quotientLess : quotient.val < gap.val := by
      have quotientLe : gap.val / modulus.val ≤ gap.val := Nat.div_le_self _ _
      have decomp := Nat.div_add_mod gap.val modulus.val
      have multiple : quotient.val ≤ modulus.val * quotient.val := Nat.le_mul_of_pos_left _ positive
      rw [quotientValue] at multiple
      omega
    obtain ⟨value, run, valueExact⟩ := add_success quotient 1#usize (by scalar_tac)
    refine ⟨value, run, ?_⟩
    rw [ceilDiv_quotient _ _ positive, ← gapValue]
    simp only [show gap.val % modulus.val ≠ 0 by omega, ite_false]
    simpa [quotientValue] using valueExact

theorem level_phase {Atom : Type*} [DecidableEq Atom]
    (cost : Minerva.Intuit.WeightedObserver.Cost Atom)
    (menu : Minerva.Intuit.WeightedObserver.Menu) (weight phase modulus : Std.Usize)
    (atoms : Finset Atom) (positive : 0 < modulus.val)
    (weightExact : weight.val = cost.sum atoms)
    (modulusExact : modulus.val = Minerva.Intuit.SymbolicForcing.Menu.modulus menu) :
    ∃ value, symbolic.arithmetic.level weight phase modulus = ok (.Ok value) ∧
      value.val = Minerva.Intuit.SymbolicForcing.level cost menu phase.val atoms := by
  obtain ⟨value, run, exactValue⟩ := level weight phase modulus positive
  refine ⟨value, run, ?_⟩
  simpa only [Minerva.Intuit.SymbolicForcing.level,
    Minerva.Intuit.WeightedObserver.Principal.boundary, weightExact, modulusExact] using exactValue

theorem shift_phase (menu : Minerva.Intuit.WeightedObserver.Menu)
    (nonempty : menu.demands.Nonempty) (residue cost modulus : Std.Usize)
    (modulusExact : modulus.val = Minerva.Intuit.SymbolicForcing.Menu.delta menu nonempty)
    (residueBound : residue.val < modulus.val) :
    ∃ value, symbolic.arithmetic.shift residue cost modulus = ok value ∧
      value.val = (Minerva.Intuit.SymbolicForcing.shift menu nonempty
        ⟨residue.val, modulusExact ▸ residueBound⟩ cost.val).val := by
  have positive : 0 < modulus.val := modulusExact ▸
    Minerva.Intuit.SymbolicForcing.Menu.delta_positive menu nonempty
  obtain ⟨value, run, exactValue⟩ := shift residue cost modulus positive residueBound
  exact ⟨value, run, by simpa only [Minerva.Intuit.SymbolicForcing.shift,
    Minerva.Intuit.SymbolicForcing.residue, modulusExact] using exactValue⟩

end Minerva.Verification.Intuit.SymbolicForcing.Arithmetic

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.decodeCutoff_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.decodeCutoff_injective

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.add

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.add_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.add_success

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.add_refusal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.add_refusal_iff

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.less' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.less

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.minimum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.minimum

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.maximum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.maximum

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.increase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.increase

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.increase_refusal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.increase_refusal_iff

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.increase_finite_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.increase_finite_success

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.increase_infinity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.increase_infinity

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.contains_dense' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.contains_dense

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.contains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.contains

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.contains_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.contains_decode

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.residue_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.residue_add

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.shift

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.level' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.level

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.level_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.level_phase

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.shift_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.shift_phase


/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.Cutoff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.Cutoff

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.decodeCutoff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.decodeCutoff

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.AddOutcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.AddOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.IncreaseOutcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Arithmetic.IncreaseOutcome
