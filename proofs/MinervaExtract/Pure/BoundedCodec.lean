import Pure.Types

/-!
The consuming-prefix laws on the executable Rust domain.

Inputs are `Slice`s and allowances are `U64`s. The generic list codec remains
the unbounded algebra; this interface does not pretend that appending an
arbitrary mathematical suffix produces a Rust slice.
-/
namespace MinervaExtract.SliceConsumingPrefixCodec

open Aeneas Aeneas.Std

universe u v

/-- A prefix codec whose input and allowance bounds are carried by its types. -/
structure Codec (Symbol : Type u) (Value : Type v) where
  encode : Value → Slice Symbol
  decode : Std.U64 → Slice Symbol →
    Option (Value × Slice Symbol × Std.U64)
  static : Value → Prop
  cost : Value → Nat

variable {Symbol : Type u} {Value : Type v}

/-- Admission is static validity plus an exact `u64` remainder. -/
def Codec.admissible (codec : Codec Symbol Value)
    (budget : Std.U64) (value : Value) : Prop :=
  codec.static value ∧
    ∃ remainder : Std.U64,
      codec.cost value + remainder.val = budget.val

/-- Success laws for a codec over the concrete slice and allowance domain. -/
structure Laws (codec : Codec Symbol Value) : Prop where
  /-- Every bounded canonical concatenation decodes with its tail intact. -/
  roundTrip : ∀ {budget value input tail},
    codec.admissible budget value →
    input.val = (codec.encode value).val ++ tail.val →
    ∃ remainder,
      codec.decode budget input = some (value, tail, remainder)
  /-- Every success consumed exactly the canonical encoding of its value. -/
  canonical : ∀ {budget input value tail remainder},
    codec.decode budget input = some (value, tail, remainder) →
    input.val = (codec.encode value).val ++ tail.val
  /-- Successful values satisfy their budget-independent invariant. -/
  staticSound : ∀ {budget input value tail remainder},
    codec.decode budget input = some (value, tail, remainder) →
    codec.static value
  /-- The semantic cost and returned remainder rebuild the supplied `u64`. -/
  conserve : ∀ {budget input value tail remainder},
    codec.decode budget input = some (value, tail, remainder) →
    codec.cost value + remainder.val = budget.val

variable {codec : Codec Symbol Value}

/-- Conservation supplies the exact bounded admission witness. -/
theorem sound (laws : Laws codec) {budget input value tail remainder}
    (success : codec.decode budget input =
      some (value, tail, remainder)) :
    codec.admissible budget value :=
  ⟨laws.staticSound success, remainder, laws.conserve success⟩

/-- Success has one normal form on the bounded executable domain. -/
theorem success_iff (laws : Laws codec)
    {budget input value tail remainder} :
    codec.decode budget input = some (value, tail, remainder) ↔
      codec.static value ∧
        input.val = (codec.encode value).val ++ tail.val ∧
        codec.cost value + remainder.val = budget.val := by
  constructor
  · intro success
    exact ⟨laws.staticSound success, laws.canonical success,
      laws.conserve success⟩
  · rintro ⟨static, spelling, conservation⟩
    obtain ⟨returned, decoded⟩ :=
      laws.roundTrip ⟨static, remainder, conservation⟩ spelling
    have returnedEq : returned = remainder := by
      apply UScalar.eq_of_val_eq
      exact Nat.add_left_cancel
        ((laws.conserve decoded).trans conservation.symm)
    simpa [returnedEq] using decoded

/-- Two bounded values are jointly admissible when one machine allowance funds
    both. -/
def JointlyAdmissible (codec : Codec Symbol Value)
    (left right : Value) : Prop :=
  ∃ budget, codec.admissible budget left ∧ codec.admissible budget right

/-- No jointly admissible canonical slice is a strict prefix of another. -/
theorem encode_suffix_eq_empty (laws : Laws codec) {left right : Value}
    (joint : JointlyAdmissible codec left right)
    {suffix : Slice Symbol}
    (encoded : (codec.encode right).val =
      (codec.encode left).val ++ suffix.val) :
    left = right ∧ suffix = Aeneas.Std.Slice.new Symbol := by
  obtain ⟨budget, leftAdmissible, rightAdmissible⟩ := joint
  let empty : Slice Symbol := Aeneas.Std.Slice.new Symbol
  obtain ⟨leftRemainder, leftDecoded⟩ := laws.roundTrip
    (input := codec.encode right) (tail := suffix) leftAdmissible encoded
  obtain ⟨rightRemainder, rightDecoded⟩ := laws.roundTrip
    (input := codec.encode right) (tail := empty) rightAdmissible (by
      simp [empty, Aeneas.Std.Slice.new])
  have outputsEqual :
      (left, suffix, leftRemainder) = (right, empty, rightRemainder) :=
    Option.some.inj (leftDecoded.symm.trans rightDecoded)
  exact ⟨congrArg Prod.fst outputsEqual,
    congrArg (fun output => output.2.1) outputsEqual⟩

/-- Canonical encodings are injective among jointly admissible bounded values. -/
theorem encode_injective (laws : Laws codec) {left right : Value}
    (joint : JointlyAdmissible codec left right)
    (encoded : codec.encode left = codec.encode right) :
    left = right := by
  let empty : Slice Symbol := Aeneas.Std.Slice.new Symbol
  apply (encode_suffix_eq_empty laws joint (suffix := empty) ?_).1
  rw [← encoded]
  simp [empty, Aeneas.Std.Slice.new]

/-- Admission is static validity plus a representable natural cost. -/
theorem Codec.admissible_iff_static_cost_le (codec : Codec Symbol Value)
    {budget : Std.U64} {value : Value} :
    codec.admissible budget value ↔
      codec.static value ∧ codec.cost value ≤ budget.val := by
  constructor
  · rintro ⟨static, remainder, conservation⟩
    exact ⟨static, by omega⟩
  · rintro ⟨static, costBound⟩
    let remainder : Std.U64 := UScalar.ofNatCore
      (budget.val - codec.cost value) (by
        have budgetBound : budget.val < 2 ^ UScalarTy.U64.numBits := by
          scalar_tac
        omega)
    refine ⟨static, remainder, ?_⟩
    rw [show remainder.val = budget.val - codec.cost value by simp [remainder]]
    omega

/-- Admission is monotone in the concrete machine allowance. -/
theorem Codec.admissible_mono (codec : Codec Symbol Value)
    {smaller larger : Std.U64} {value : Value}
    (allowance : smaller.val ≤ larger.val)
    (admissible : codec.admissible smaller value) :
    codec.admissible larger value := by
  rw [codec.admissible_iff_static_cost_le] at admissible ⊢
  exact ⟨admissible.1, admissible.2.trans allowance⟩

/-- Two individual admissions join at the larger concrete allowance. -/
theorem jointlyAdmissible_of_admissible
    {leftBudget rightBudget : Std.U64} {left right : Value}
    (leftAdmissible : codec.admissible leftBudget left)
    (rightAdmissible : codec.admissible rightBudget right) :
    JointlyAdmissible codec left right := by
  let commonBudget : Std.U64 :=
    if leftBudget.val ≤ rightBudget.val then rightBudget else leftBudget
  have leftFits : leftBudget.val ≤ commonBudget.val := by
    simp only [commonBudget]
    split <;> omega
  have rightFits : rightBudget.val ≤ commonBudget.val := by
    simp only [commonBudget]
    split <;> omega
  exact ⟨commonBudget,
    codec.admissible_mono leftFits leftAdmissible,
    codec.admissible_mono rightFits rightAdmissible⟩

/-- Successful decodes of one bounded input have one value and tail across
    allowances. -/
theorem decode_value_tail_unique (laws : Laws codec)
    {leftBudget rightBudget : Std.U64} {input : Slice Symbol}
    {left right : Value} {leftTail rightTail : Slice Symbol}
    {leftRemainder rightRemainder : Std.U64}
    (leftDecoded : codec.decode leftBudget input =
      some (left, leftTail, leftRemainder))
    (rightDecoded : codec.decode rightBudget input =
      some (right, rightTail, rightRemainder)) :
    left = right ∧ leftTail = rightTail := by
  obtain ⟨_commonBudget, leftAdmissible, rightAdmissible⟩ :=
    jointlyAdmissible_of_admissible
      (sound laws leftDecoded) (sound laws rightDecoded)
  obtain ⟨leftCommonRemainder, leftCommon⟩ := laws.roundTrip
    leftAdmissible (laws.canonical leftDecoded)
  obtain ⟨rightCommonRemainder, rightCommon⟩ := laws.roundTrip
    rightAdmissible (laws.canonical rightDecoded)
  have outputsEqual :
      (left, leftTail, leftCommonRemainder) =
        (right, rightTail, rightCommonRemainder) :=
    Option.some.inj (leftCommon.symm.trans rightCommon)
  exact ⟨congrArg Prod.fst outputsEqual,
    congrArg (fun output => output.2.1) outputsEqual⟩

/-- Across allowances, successful residuals differ exactly as the allowances
    do. -/
theorem decode_remainder_balance (laws : Laws codec)
    {leftBudget rightBudget : Std.U64} {input : Slice Symbol}
    {left right : Value} {leftTail rightTail : Slice Symbol}
    {leftRemainder rightRemainder : Std.U64}
    (leftDecoded : codec.decode leftBudget input =
      some (left, leftTail, leftRemainder))
    (rightDecoded : codec.decode rightBudget input =
      some (right, rightTail, rightRemainder)) :
    leftRemainder.val + rightBudget.val =
      rightRemainder.val + leftBudget.val := by
  have valueEq :=
    (decode_value_tail_unique laws leftDecoded rightDecoded).1
  have leftConserve := laws.conserve leftDecoded
  have rightConserve := laws.conserve rightDecoded
  subst right
  omega

/-- Successful whole-input decodes are value-functional across allowances. -/
theorem decode_whole_value_unique (laws : Laws codec)
    {leftBudget rightBudget : Std.U64} {input : Slice Symbol}
    {left right : Value} {leftRemainder rightRemainder : Std.U64}
    (leftDecoded : codec.decode leftBudget input =
      some (left, Aeneas.Std.Slice.new Symbol, leftRemainder))
    (rightDecoded : codec.decode rightBudget input =
      some (right, Aeneas.Std.Slice.new Symbol, rightRemainder)) :
    left = right :=
  (decode_value_tail_unique laws leftDecoded rightDecoded).1

end MinervaExtract.SliceConsumingPrefixCodec

/-! The bounded algebra has no generated or domain-specific axioms. -/

/-- info: 'MinervaExtract.SliceConsumingPrefixCodec.sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.SliceConsumingPrefixCodec.sound

/-- info: 'MinervaExtract.SliceConsumingPrefixCodec.success_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.SliceConsumingPrefixCodec.success_iff

/-- info: 'MinervaExtract.SliceConsumingPrefixCodec.encode_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.SliceConsumingPrefixCodec.encode_injective

/-- info: 'MinervaExtract.SliceConsumingPrefixCodec.encode_suffix_eq_empty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.SliceConsumingPrefixCodec.encode_suffix_eq_empty

/-- info: 'MinervaExtract.SliceConsumingPrefixCodec.Codec.admissible_iff_static_cost_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.SliceConsumingPrefixCodec.Codec.admissible_iff_static_cost_le

/-- info: 'MinervaExtract.SliceConsumingPrefixCodec.Codec.admissible_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.SliceConsumingPrefixCodec.Codec.admissible_mono

/-- info: 'MinervaExtract.SliceConsumingPrefixCodec.jointlyAdmissible_of_admissible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.SliceConsumingPrefixCodec.jointlyAdmissible_of_admissible

/-- info: 'MinervaExtract.SliceConsumingPrefixCodec.decode_value_tail_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.SliceConsumingPrefixCodec.decode_value_tail_unique

/-- info: 'MinervaExtract.SliceConsumingPrefixCodec.decode_remainder_balance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.SliceConsumingPrefixCodec.decode_remainder_balance

/-- info: 'MinervaExtract.SliceConsumingPrefixCodec.decode_whole_value_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.SliceConsumingPrefixCodec.decode_whole_value_unique
