/-!
# ExactSum64 superaccumulator lab (`hce/src/exact_sum.rs`)

Formalizes the unmechanized 4,352-bit Kulisch exact IEEE-754 binary64 sum and
dot-product superaccumulator in `hce/src/exact_sum.rs` (68 little-endian `u64`
limbs, `EXPONENT_BIAS = 2148`, `SUBNORMAL_LSB = 1074`, 155 overflow headroom
bits above `f64::MAX^2`).

Ten competing hypotheses (`E1` through `E10`) are tested by sharp counterexamples
and general theorems on core Lean 4.31.0 (no Mathlib, no imports, zero `sorry`):

- `E1`: IEEE-754 floating-point summation is order-independent and recovers small terms. (Refuted)
- `E2`: Kahan compensated summation recovers exact sums of finite floats. (Refuted)
- `E3`: Double rounding through 80-bit extended (`p=64`) preserves binary64 ties-to-even. (Refuted)
- `E4`: Sign-flip check (`!old_neg && new_neg`) catches all two's-complement add overflows. (Refuted & Repaired)
- `E5`: Two's-complement `negate` and `abs_limbs` are total on valid superaccumulator states. (Refuted & Repaired)
- `E6`: Sequential `add` (or narrow-guard `delta` staging) is order-independent at extremes. (Refuted & Repaired)
- `E7`: `(round_bit && (sticky || odd))` matches exact mathematical nearest-even rounding. (Proved)
- `E8`: Subnormal-to-normal carry or `trunc_bits + 1` outward bracketing breaks across IEEE-754 boundaries. (Refuted & Proved)
- `E9`: Two's-complement comparison requires decoding/negation instead of sign + MSB-to-LSB limb order. (Refuted & Proved)
- `E10`: `ExactSum64`'s 68-limb layout guarantees panic-free indexing and `d < 2^4351` headroom for every finite `f64 * f64` product. (Proved)
-/

namespace ExactSum

/-! ## 1. Exact fixed-precision rounding model (for E1, E2, E3 counterexamples) -/

/-- Round non-negative integer `mag` to nearest multiple of `2^shift` (ties to even),
returning the integer quotient `q` representing `q * 2^shift`. -/
def roundShiftNE (mag shift : Nat) : Nat :=
  if shift == 0 then mag
  else
    let q := mag / (2 ^ shift)
    let r := mag % (2 ^ shift)
    let half := 2 ^ (shift - 1)
    if r > half || (r == half && q % 2 == 1) then q + 1 else q

/-- Round signed integer `v` to nearest multiple of `2^shift` (ties to even). -/
def roundIntShiftNE (v : Int) (shift : Nat) : Int :=
  let step : Int := (2 ^ shift : Nat)
  if v ≥ 0 then
    (roundShiftNE v.toNat shift : Int) * step
  else
    - ((roundShiftNE (-v).toNat shift : Int) * step)

/-- Bit length `floor(log2 n) + 1` for `n ≥ 1` (`0` for `n = 0`). -/
def bitLen : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let rec go (fuel m acc : Nat) : Nat :=
      match fuel with
      | 0 => acc
      | fuel' + 1 => if m == 0 then acc else go fuel' (m / 2) (acc + 1)
    go (n + 1) (n + 1) 0

/-- Round integer `v` to `p`-bit binary floating-point significand precision (`p ≥ 2`,
unbounded exponent, ties to even), operating on exact integers (scaling by `2^0`). -/
def roundFloatInt (p : Nat) (v : Int) : Int :=
  let mag := v.natAbs
  let bl := bitLen mag
  if bl ≤ p then v
  else roundIntShiftNE v (bl - p)

def fAdd (p : Nat) (a b : Int) : Int := roundFloatInt p (a + b)

/-- Standard Kahan compensated summation in `p`-bit binary precision (over exact integers). -/
def kahanSum (p : Nat) (xs : List Int) : Int :=
  let rec go (sum c : Int) : List Int → Int
    | [] => sum
    | x :: rest =>
      let y := fAdd p x (-c)
      let t := fAdd p sum y
      let c' := fAdd p (fAdd p t (-sum)) (-y)
      go t c' rest
  go 0 0 xs

def exactSumInt : List Int → Int
  | [] => 0
  | x :: xs => x + exactSumInt xs

/-! ## 2. E1, E2, E3 refutations -/

/-- E1 refutation: in `p = 4` (and identically at binary64 `p = 53`), IEEE-754 floating-point
addition is non-associative and suffers catastrophic cancellation:
`(16 + 1) + (-16) = 0 ≠ 1 = (16 + (-16)) + 1`. -/
theorem e1_float_order_dependence_and_catastrophic_cancellation :
    let p := 4
    let big : Int := 16 -- 2^p: `big + 1` is an exact midpoint above even `big`, rounds to `big`!
    fAdd p (fAdd p big 1) (-big) = 0 ∧
    fAdd p (fAdd p big (-big)) 1 = 1 ∧
    exactSumInt [big, 1, -big] = 1 ∧
    exactSumInt [big, -big, 1] = 1 := by
  decide

/-- E1 binary64-scale witness (`p = 53`): `(2^53 + 1) + (-2^53) = 0` under IEEE-754 nearest-even,
while exact sum is `1`. -/
theorem e1_binary64_scale_cancellation :
    let big : Int := 2 ^ 53
    roundIntShiftNE (big + 1) 1 = big ∧
    (big + 1) + (-big) = 1 := by
  decide

/-- E2 refutation: Kahan compensated summation fails with 100% relative error on the 3-scale
input `[1, 32, 1, -32]` at `p = 4` (exact analogue of `[1, 2^54, 1, -2^54]` in binary64):
Kahan returns `0`, whereas exact superaccumulation returns `2`! -/
theorem e2_kahan_compensated_summation_fails :
    let p := 4
    let xs : List Int := [1, 32, 1, -32]
    kahanSum p xs = 0 ∧
    exactSumInt xs = 2 ∧
    kahanSum p xs ≠ exactSumInt xs := by
  decide

/-- E3 refutation (double-rounding breaks IEEE-754 ties-to-even at real binary64 vs 80-bit
extended precision!):
Scale units to `2^-64` (`1.0 = 2^64`). Consider `v = (1 + 2^-52) + 2^-53 - 2^-64`, i.e.,
`mag = 2^64 + 2^12 + 2^11 - 1` (strictly below the binary64 midpoint `2^64 + 2^12 + 2^11`).
- Exact single rounding to binary64 (`shift = 12`) returns `q = 2^52 + 1` (`1 + 2^-52`).
- First rounding to 80-bit extended (`shift = 1`, `p = 64`) ties to even UPWARD to `2^64 + 2^12 + 2^11`,
  and second rounding to binary64 (`shift = 11` from extended ULP) ties to even UPWARD AGAIN
  to `q = 2^52 + 2` (`1 + 2 * 2^-52`)! -/
theorem e3_double_rounding_80bit_to_64bit_fails :
    let mag : Nat := 2 ^ 64 + 2 ^ 12 + 2 ^ 11 - 1
    let direct64 := roundShiftNE mag 12
    let step80 := roundShiftNE mag 1
    let double64 := roundShiftNE step80 11
    direct64 = 2 ^ 52 + 1 ∧
    double64 = 2 ^ 52 + 2 ∧
    direct64 ≠ double64 := by
  decide

/-! ## 3. Two's-complement fixed-width superaccumulator model (E4, E5, E6, E9) -/

/-- Signed mathematical value of a `W`-bit unsigned word `u < 2^W` (`W ≥ 1`):
`u` if `u < 2^(W - 1)`, else `u - 2^W`. -/
def isNegWord (W u : Nat) : Bool :=
  decide (2 ^ (W - 1) ≤ u)

def toSigned (W u : Nat) : Int :=
  if u < 2 ^ (W - 1) then (u : Int) else (u : Int) - ((2 ^ W : Nat) : Int)

def minSigned (W : Nat) : Int := - ((2 ^ (W - 1) : Nat) : Int)
def maxSigned (W : Nat) : Int := ((2 ^ (W - 1) : Nat) : Int) - 1

abbrev inSignedRange (W : Nat) (x : Int) : Prop :=
  minSigned W ≤ x ∧ x ≤ maxSigned W

private theorem pow_two_split {W : Nat} (hW : 1 ≤ W) :
    2 ^ W = 2 ^ (W - 1) + 2 ^ (W - 1) := by
  have h1 : W = (W - 1) + 1 := by omega
  calc
    2 ^ W = 2 ^ ((W - 1) + 1) := congrArg (2 ^ ·) h1
    _ = 2 ^ (W - 1) * 2 := Nat.pow_succ 2 (W - 1)
    _ = 2 ^ (W - 1) + 2 ^ (W - 1) := by omega

theorem toSigned_in_range {W u : Nat} (hW : 1 ≤ W) (hu : u < 2 ^ W) :
    inSignedRange W (toSigned W u) := by
  have hpow := pow_two_split hW
  unfold inSignedRange toSigned minSigned maxSigned
  split <;> omega

/-- Wrapping addition of unsigned `d` modulo `2^W`, with `ExactSum64`'s sign-flip overflow check
(`!old_neg && new_neg`). -/
def addPosChecked (W u d : Nat) : Option Nat :=
  let next := (u + d) % (2 ^ W)
  if !isNegWord W u && isNegWord W next then none else some next

/-- Wrapping subtraction of unsigned `d` modulo `2^W`, with `ExactSum64`'s sign-flip overflow check
(`old_neg && !new_neg`). -/
def subPosChecked (W u d : Nat) : Option Nat :=
  let dMod := d % (2 ^ W)
  let next := (u + (2 ^ W - dMod)) % (2 ^ W)
  if isNegWord W u && !isNegWord W next then none else some next

/-- E4 refutation: when `d ≥ 2^(W - 1)`, the sign-flip check `!old_neg && new_neg` FAILS!
On `W = 8`, starting from `u = 64` (`+64`) and adding `d = 192` (`3 * 2^6`):
mathematical sum `64 + 192 = 256 > 127` overflows `i8`, yet `(64 + 192) % 256 = 0` has
`old_neg = false` AND `new_neg = false`, so `addPosChecked` silently succeeds with `0`! -/
theorem e4_sign_flip_check_fails_for_large_addend :
    let W : Nat := 8
    let u : Nat := 64
    let d : Nat := 192
    ¬ inSignedRange W (toSigned W u + (d : Int)) ∧
    addPosChecked W u d = some 0 := by
  decide

/-- E4 positive repair theorem (certifying `hce/src/exact_sum.rs:403-426`!):
Whenever `d < 2^(W - 1)` (guaranteed in `ExactSum64` by `E10`'s 155 guard bits!),
the sign-flip check `!old_neg && new_neg` is 100% SOUND AND COMPLETE:
- `addPosChecked W u d = some next` iff `inSignedRange W (toSigned W u + d)`,
  and when it returns `some next`, `next < 2^W` and `toSigned W next = toSigned W u + d`! -/
theorem e4_addPosChecked_exact_of_small_addend {W u d : Nat} (hW : 1 ≤ W)
    (hu : u < 2 ^ W) (hd : d < 2 ^ (W - 1)) :
    (∀ next, addPosChecked W u d = some next →
      next < 2 ^ W ∧ toSigned W next = toSigned W u + (d : Int) ∧
      inSignedRange W (toSigned W u + (d : Int))) ∧
    (inSignedRange W (toSigned W u + (d : Int)) →
      ∃ next, addPosChecked W u d = some next ∧ toSigned W next = toSigned W u + (d : Int)) := by
  have hpow := pow_two_split hW
  have hpowPos : 0 < 2 ^ W := Nat.pow_pos (by omega)
  unfold addPosChecked isNegWord toSigned inSignedRange minSigned maxSigned
  by_cases hneg : u < 2 ^ (W - 1)
  · have hmod : (u + d) % 2 ^ W = u + d := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hnotneg : ¬ (2 ^ (W - 1) ≤ u) := by omega
    simp only [hneg, hnotneg, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte]
    by_cases hov : 2 ^ (W - 1) ≤ u + d
    · simp only [hov, decide_true, ↓reduceIte]
      refine ⟨(fun _ h => by cases h), ?_⟩
      intro hr; omega
    · simp only [hov, decide_false]
      have hlt : u + d < 2 ^ (W - 1) := by omega
      refine ⟨?_, ?_⟩
      · intro next hn
        injection hn with hne; subst hne
        simp only [hlt, ↓reduceIte]
        exact ⟨by omega, by omega, by omega⟩
      · intro _
        refine ⟨u + d, rfl, ?_⟩
        simp only [hlt, ↓reduceIte]
        omega
  · have hge : 2 ^ (W - 1) ≤ u := by omega
    simp only [hneg, hge, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hlt2 : (u + d) % 2 ^ W < 2 ^ W := Nat.mod_lt _ hpowPos
    have hts : (if (u + d) % 2 ^ W < 2 ^ (W - 1) then (((u + d) % 2 ^ W : Nat) : Int)
                else (((u + d) % 2 ^ W : Nat) : Int) - ((2 ^ W : Nat) : Int)) =
                (u : Int) - ((2 ^ W : Nat) : Int) + (d : Int) := by
      by_cases hwrap : u + d < 2 ^ W
      · have hmod : (u + d) % 2 ^ W = u + d := Nat.mod_eq_of_lt hwrap
        rw [hmod]
        have hstill : ¬ (u + d < 2 ^ (W - 1)) := by omega
        simp only [hstill, ↓reduceIte]
        omega
      · have hmod : (u + d) % 2 ^ W = u + d - 2 ^ W := by
          have hadd : u + d = (u + d - 2 ^ W) + 2 ^ W := by omega
          calc
            (u + d) % 2 ^ W = ((u + d - 2 ^ W) + 2 ^ W) % 2 ^ W := congrArg (· % 2 ^ W) hadd
            _ = (u + d - 2 ^ W) % 2 ^ W := Nat.add_mod_right _ _
            _ = u + d - 2 ^ W := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hpos : u + d - 2 ^ W < 2 ^ (W - 1) := by omega
        simp only [hpos, ↓reduceIte]
        omega
    refine ⟨?_, ?_⟩
    · intro next hn
      injection hn with hne; subst hne
      exact ⟨hlt2, hts, by omega⟩
    · intro _
      exact ⟨(u + d) % 2 ^ W, rfl, hts⟩

/-- E4 symmetric repair for subtracting `d < 2^(W - 1)`:
`subPosChecked W u d = some next` iff `inSignedRange W (toSigned W u - d)`. -/
theorem e4_subPosChecked_exact_of_small_addend {W u d : Nat} (hW : 1 ≤ W)
    (hu : u < 2 ^ W) (hd : d < 2 ^ (W - 1)) :
    (∀ next, subPosChecked W u d = some next →
      next < 2 ^ W ∧ toSigned W next = toSigned W u - (d : Int) ∧
      inSignedRange W (toSigned W u - (d : Int))) ∧
    (inSignedRange W (toSigned W u - (d : Int)) →
      ∃ next, subPosChecked W u d = some next ∧ toSigned W next = toSigned W u - (d : Int)) := by
  have hpow := pow_two_split hW
  have hpowPos : 0 < 2 ^ W := Nat.pow_pos (by omega)
  have hdMod : d % 2 ^ W = d := Nat.mod_eq_of_lt (by omega)
  unfold subPosChecked isNegWord toSigned inSignedRange minSigned maxSigned
  rw [hdMod]
  dsimp only
  by_cases hneg : u < 2 ^ (W - 1)
  · have hnotneg : ¬ (2 ^ (W - 1) ≤ u) := by omega
    simp only [hneg, hnotneg, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hlt2 : (u + (2 ^ W - d)) % 2 ^ W < 2 ^ W := Nat.mod_lt _ hpowPos
    have hts : (if (u + (2 ^ W - d)) % 2 ^ W < 2 ^ (W - 1) then (((u + (2 ^ W - d)) % 2 ^ W : Nat) : Int)
                else (((u + (2 ^ W - d)) % 2 ^ W : Nat) : Int) - ((2 ^ W : Nat) : Int)) =
                (u : Int) - (d : Int) := by
      by_cases hge : d ≤ u
      · have hmod : (u + (2 ^ W - d)) % 2 ^ W = u - d := by
          have hadd : u + (2 ^ W - d) = (u - d) + 2 ^ W := by omega
          calc
            (u + (2 ^ W - d)) % 2 ^ W = ((u - d) + 2 ^ W) % 2 ^ W := congrArg (· % 2 ^ W) hadd
            _ = (u - d) % 2 ^ W := Nat.add_mod_right _ _
            _ = u - d := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hpos : u - d < 2 ^ (W - 1) := by omega
        simp only [hpos, ↓reduceIte]
        omega
      · have hmod : (u + (2 ^ W - d)) % 2 ^ W = u + (2 ^ W - d) := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hneg' : ¬ (u + (2 ^ W - d) < 2 ^ (W - 1)) := by omega
        simp only [hneg', ↓reduceIte]
        omega
    exact ⟨fun next hn => by injection hn with hne; subst hne; exact ⟨hlt2, hts, by omega⟩,
           fun _ => ⟨_, rfl, hts⟩⟩
  · have hge : 2 ^ (W - 1) ≤ u := by omega
    have hmod : (u + (2 ^ W - d)) % 2 ^ W = u - d := by
      have hadd : u + (2 ^ W - d) = (u - d) + 2 ^ W := by omega
      calc
        (u + (2 ^ W - d)) % 2 ^ W = ((u - d) + 2 ^ W) % 2 ^ W := congrArg (· % 2 ^ W) hadd
        _ = (u - d) % 2 ^ W := Nat.add_mod_right _ _
        _ = u - d := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    simp only [hneg, hge, decide_true, Bool.true_and, ↓reduceIte]
    by_cases hov : u - d < 2 ^ (W - 1)
    · have hnotge : ¬ (2 ^ (W - 1) ≤ u - d) := by omega
      simp only [hnotge, decide_false, Bool.not_false, ↓reduceIte]
      refine ⟨(fun _ h => by cases h), ?_⟩
      intro hr; omega
    · have hge' : 2 ^ (W - 1) ≤ u - d := by omega
      simp only [hge', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · intro next hn
        injection hn with hne; subst hne
        simp only [hov, ↓reduceIte]
        exact ⟨by omega, by omega, by omega⟩
      · intro _
        refine ⟨u - d, rfl, ?_⟩
        simp only [hov, ↓reduceIte]
        omega

/-! ## 4. E5: asymmetric two's-complement minimum (`negate` & `abs_limbs`) -/

/-- Two's-complement checked negation (`(!u + 1) mod 2^W`), refusing `u = 2^(W - 1)`. -/
def negateChecked (W u : Nat) : Option Nat :=
  let next := (2 ^ W - u) % 2 ^ W
  if isNegWord W u && isNegWord W next then none else some next

/-- E5 refutation and exact repair:
(a) `minWord = 2^(W - 1)` (`-2^(W - 1)`) wraps back to itself and MUST be refused (`none`).
(b) Every `u < 2^W` with `u ≠ 2^(W - 1)` negates cleanly to `-toSigned W u`. -/
theorem e5_negateChecked_exact {W u : Nat} (hW : 1 ≤ W) (hu : u < 2 ^ W) :
    negateChecked W (2 ^ (W - 1)) = none ∧
    (u ≠ 2 ^ (W - 1) →
      ∃ next, negateChecked W u = some next ∧ next < 2 ^ W ∧ toSigned W next = - toSigned W u) := by
  have hpow := pow_two_split hW
  have hHpos : 0 < 2 ^ (W - 1) := Nat.pow_pos (by omega)
  refine ⟨?_, ?_⟩
  · unfold negateChecked isNegWord
    have hsub : (2 ^ W - 2 ^ (W - 1)) % 2 ^ W = 2 ^ (W - 1) := by
      have : 2 ^ W - 2 ^ (W - 1) = 2 ^ (W - 1) := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    simp
  · intro hne
    unfold negateChecked isNegWord toSigned
    by_cases h0 : u = 0
    · subst h0
      have hmod : (2 ^ W - 0) % 2 ^ W = 0 := by simp
      rw [hmod]
      have hnot : ¬ (2 ^ (W - 1) ≤ 0) := by omega
      simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨0, rfl, by omega, by simp [hHpos]⟩
    · have hmod : (2 ^ W - u) % 2 ^ W = 2 ^ W - u := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      by_cases hlt : u < 2 ^ (W - 1)
      · have hnot : ¬ (2 ^ (W - 1) ≤ u) := by omega
        have hnot2 : ¬ (2 ^ W - u < 2 ^ (W - 1)) := by omega
        simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hlt]
        exact ⟨2 ^ W - u, rfl, by omega, by omega⟩
      · have hgt : 2 ^ (W - 1) < u := by omega
        have hnot2 : ¬ (2 ^ (W - 1) ≤ 2 ^ W - u) := by omega
        have hlt2 : 2 ^ W - u < 2 ^ (W - 1) := by omega
        simp only [hnot2, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hlt]
        exact ⟨2 ^ W - u, rfl, by omega, by omega⟩

/-! ## 5. E6: extremal & narrow-guard order dependence vs `delta`-staging capacity theorem -/

/-- Checked sequential signed-range addition (`ExactSum64::add` specification). -/
def checkedSeqAdd (W : Nat) (acc : Int) : List Int → Option Int
  | [] => some acc
  | x :: xs =>
    let next := acc + x
    if minSigned W ≤ next ∧ next ≤ maxSigned W then checkedSeqAdd W next xs else none

/-- `delta`-staged slice addition (`ExactSum64::add_slice` specification):
accumulates `xs` from `0` first, then adds `delta` to `acc`. -/
def stagedSliceAdd (W : Nat) (acc : Int) (xs : List Int) : Option Int :=
  match checkedSeqAdd W 0 xs with
  | none => none
  | some delta =>
    let next := acc + delta
    if minSigned W ≤ next ∧ next ≤ maxSigned W then some next else none

/-- E6 refutation:
(a) At `minSigned 8 = -128`, sequential `add` fails on `[-1, 1]` while succeeding on `[1, -1]`,
    whereas `stagedSliceAdd` succeeds identically in BOTH orders!
(b) Even with `delta`-staging, on narrow guard width (`W = 4`, range `[-8, 7]`), `[4, 4, -4, -4]`
    overflows `delta` (`4 + 4 = 8 > 7`) while `[4, -4, 4, -4]` succeeds with `0`! -/
theorem e6_extremal_and_narrow_guard_order_dependence :
    (checkedSeqAdd 8 (-128) [-1, 1] = none ∧
     checkedSeqAdd 8 (-128) [1, -1] = some (-128) ∧
     stagedSliceAdd 8 (-128) [-1, 1] = some (-128) ∧
     stagedSliceAdd 8 (-128) [1, -1] = some (-128)) ∧
    (stagedSliceAdd 4 0 [4, 4, -4, -4] = none ∧
     stagedSliceAdd 4 0 [4, -4, 4, -4] = some 0) := by
  decide

private theorem checkedSeqAdd_of_bound {W : Nat} (xs : List Int) (M : Nat)
    (hxs : ∀ x ∈ xs, x.natAbs ≤ M) :
    ∀ acc : Int, acc.natAbs + xs.length * M < 2 ^ (W - 1) →
      checkedSeqAdd W acc xs = some (acc + exactSumInt xs) := by
  induction xs with
  | nil =>
    intro acc _
    simp [checkedSeqAdd, exactSumInt]
  | cons x rest ih =>
    intro acc hcap
    have hx : x.natAbs ≤ M := hxs x (by simp)
    have hnextAbs : (acc + x).natAbs ≤ acc.natAbs + M := by omega
    have hrange : minSigned W ≤ acc + x ∧ acc + x ≤ maxSigned W := by
      unfold minSigned maxSigned
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hcap
      omega
    simp only [checkedSeqAdd, hrange, and_self, ↓reduceIte, exactSumInt]
    have hcap' : (acc + x).natAbs + rest.length * M < 2 ^ (W - 1) := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hcap
      omega
    have hih := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy)) (acc + x) hcap'
    rw [hih]
    congr 1; omega

/-- E6 positive capacity theorem: if every element `x ∈ xs` has `|x| ≤ M` and
`xs.length * M < 2^(W - 1)`, then `stagedSliceAdd W acc xs` NEVER spuriously overflows
inside `delta` regardless of term order, returning `some (acc + exactSumInt xs)` iff
`inSignedRange W (acc + exactSumInt xs)`! (In `ExactSum64`, `M < 2^4197` and `W - 1 = 4351`,
so any slice of `< 2^154` finite `f64` products is unconditionally permutation-invariant!) -/
theorem e6_delta_staging_capacity_exact {W M : Nat} (acc : Int) (xs : List Int)
    (hxs : ∀ x ∈ xs, x.natAbs ≤ M) (hcap : xs.length * M < 2 ^ (W - 1)) :
    stagedSliceAdd W acc xs =
      if minSigned W ≤ acc + exactSumInt xs ∧ acc + exactSumInt xs ≤ maxSigned W then
        some (acc + exactSumInt xs)
      else none := by
  unfold stagedSliceAdd
  have hdelta := checkedSeqAdd_of_bound (W := W) xs M hxs 0 (by simpa using hcap)
  simp only [Int.zero_add] at hdelta
  rw [hdelta]

/-! ## 6. E7: round-bit + sticky-bit sufficiency for exact nearest-even rounding -/

/-- Exact distance `|a - b|` in `Nat`. -/
def natDist (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

/-- Exact bit-predicate rounding matching `hce/src/exact_sum.rs:248-252` and `271-275`:
`round_bit = bit(mag, shift - 1)`, `sticky = anyBitBelow(mag, shift - 1)`, `odd = q % 2 == 1`,
round up iff `round_bit && (sticky || odd)`. -/
def roundShiftNEBits (mag shift : Nat) : Nat :=
  if shift == 0 then mag
  else
    let q := mag / 2 ^ shift
    let roundBit := (mag / 2 ^ (shift - 1)) % 2 == 1
    let sticky := mag % 2 ^ (shift - 1) != 0
    let odd := q % 2 == 1
    if roundBit && (sticky || odd) then q + 1 else q

/-- E7 bit-predicate equivalence: Rust's `round_bit && (sticky || odd)` bit predicate equals
the remainder-based `roundShiftNE mag shift` for all `shift ≥ 1`. -/
theorem e7_bit_predicate_eq_roundShiftNE (mag shift : Nat) (hsh : 1 ≤ shift) :
    roundShiftNEBits mag shift = roundShiftNE mag shift := by
  have hshne : (shift == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  unfold roundShiftNEBits roundShiftNE
  simp only [hshne, Bool.false_eq_true, ↓reduceIte]
  let half := 2 ^ (shift - 1)
  let step := 2 ^ shift
  have hhalfPos : 0 < half := Nat.pow_pos (by omega)
  have hstep : step = 2 * half := by
    have hsp := pow_two_split hsh
    change 2 ^ shift = 2 * 2 ^ (shift - 1)
    omega
  have hstepPos : 0 < step := Nat.pow_pos (by omega)
  let q := mag / step
  let r := mag % step
  have hdiv : q * step + r = mag := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod mag step
  have hrlt : r < step := Nat.mod_lt mag hstepPos
  have hmag_eq : mag = half * (2 * q) + r := by
    have : q * step = half * (2 * q) := by
      rw [hstep, Nat.mul_comm q (2 * half), Nat.mul_comm 2 half, Nat.mul_assoc]
    omega
  have hdivHalf : mag / half = 2 * q + r / half := by
    rw [hmag_eq, Nat.mul_add_div hhalfPos]
  have hmodHalf : mag % half = r % half := by
    rw [hmag_eq, Nat.mul_add_mod]
  change (if ((mag / half) % 2 == 1) && ((mag % half != 0) || (q % 2 == 1)) then q + 1 else q) =
    if (r > half) || ((r == half) && (q % 2 == 1)) then q + 1 else q
  rw [hdivHalf, hmodHalf]
  by_cases hlt : r < half
  · have hrdiv : r / half = 0 := Nat.div_eq_of_lt hlt
    have hng : ¬ (r > half) := by omega
    have hne : (r == half) = false := by simp only [beq_eq_false_iff_ne]; omega
    simp [hrdiv, hng, hne]
  · have hrge : half ≤ r := by omega
    have hrsub : r - half < half := by omega
    have hr_eq : r = half * 1 + (r - half) := by omega
    have hrdiv : r / half = 1 := by
      rw [hr_eq, Nat.mul_add_div hhalfPos, Nat.div_eq_of_lt hrsub]
    have hrmod : r % half = r - half := by
      conv => lhs; rw [hr_eq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrsub]
    have hmod2 : (2 * q + 1) % 2 = 1 := by omega
    rw [hrdiv, hrmod, hmod2]
    by_cases hgt : r > half
    · have hnz : (r - half != 0) = true := by simp only [bne_iff_ne]; omega
      simp [hgt, hnz]
    · have hreq : r = half := by omega
      rw [hreq]
      simp

/-- E7 theorem: `roundShiftNE mag shift` (and by `e7_bit_predicate_eq_roundShiftNE`, Rust's
bit predicate `round_bit && (sticky || odd)` in `hce/src/exact_sum.rs:248-252` and `271-275`)
achieves:
(1) global minimum distance `|mag - q' * 2^shift| ≤ |mag - k * 2^shift|` for ALL `k : Nat`,
(2) strict tie-breaking to even: whenever `q` and `q + 1` are equidistant from `mag`,
    `roundShiftNE mag shift % 2 = 0`! -/
theorem e7_round_sticky_exact_nearest_even (mag shift : Nat) (hsh : 1 ≤ shift) :
    let step := 2 ^ shift
    let q' := roundShiftNE mag shift
    (∀ k : Nat, natDist mag (q' * step) ≤ natDist mag (k * step)) ∧
    (∀ q : Nat, natDist mag (q * step) = natDist mag ((q + 1) * step) → q' % 2 = 0) := by
  intro step q'
  have hstep : step = 2 * 2 ^ (shift - 1) := by
    have hsp := pow_two_split hsh
    change 2 ^ shift = 2 * 2 ^ (shift - 1)
    omega
  have hstepPos : 0 < step := Nat.pow_pos (by omega)
  let q := mag / step
  let r := mag % step
  let half := 2 ^ (shift - 1)
  have hdiv : step * q + r = mag := Nat.div_add_mod mag step
  have hdiv' : q * step + r = mag := by rw [Nat.mul_comm]; exact hdiv
  have hrlt : r < step := Nat.mod_lt mag hstepPos
  have hshne : (shift == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  have hq'_eq : q' = if r > half || (r == half && q % 2 == 1) then q + 1 else q := by
    change roundShiftNE mag shift = _
    unfold roundShiftNE
    simp [hshne, q, r, half, step]
  -- Helper: any `k ≤ q` has `natDist mag (k * step) ≥ r`, and any `k ≥ q + 1` has `natDist mag (k * step) ≥ step - r`.
  have hle_dist : ∀ k, k ≤ q → r ≤ natDist mag (k * step) := by
    intro k hk
    have hkm : k * step ≤ q * step := Nat.mul_le_mul_right step hk
    unfold natDist
    have hge_m : mag ≥ k * step := by omega
    simp only [hge_m, ↓reduceIte]
    omega
  have hge_dist : ∀ k, q + 1 ≤ k → step - r ≤ natDist mag (k * step) := by
    intro k hk
    have hkm : (q + 1) * step ≤ k * step := Nat.mul_le_mul_right step hk
    rw [Nat.add_mul, Nat.one_mul] at hkm
    unfold natDist
    have hng_m : ¬ (mag ≥ k * step) := by omega
    simp only [hng_m, ↓reduceIte]
    omega
  have hq_dist : natDist mag (q * step) = r := by
    unfold natDist
    have hge_m : mag ≥ q * step := by omega
    simp only [hge_m, ↓reduceIte]
    omega
  have hq1_dist : natDist mag ((q + 1) * step) = step - r := by
    rw [Nat.add_mul, Nat.one_mul]
    unfold natDist
    have hng_m : ¬ (mag ≥ q * step + step) := by omega
    simp only [hng_m, ↓reduceIte]
    omega
  constructor
  · intro k
    rw [hq'_eq]
    by_cases hup : r > half || (r == half && q % 2 == 1)
    · simp only [hup, ↓reduceIte, hq1_dist]
      have hge_half : half ≤ r := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hup
        omega
      by_cases hk : k ≤ q
      · have := hle_dist k hk; omega
      · exact hge_dist k (by omega)
    · simp only [hup, Bool.false_eq_true, ↓reduceIte, hq_dist]
      have hle_half : r ≤ half := by
        by_cases hgt : r > half
        · exfalso; exact hup (by simp [hgt])
        · omega
      by_cases hk : k ≤ q
      · exact hle_dist k hk
      · have := hge_dist k (by omega); omega
  · intro q0 htie
    -- Exact midpoint forces `q0 = q` and `r = half`.
    have hq0_eq : q0 = q := by
      have htie' : natDist mag (q0 * step) = natDist mag (q0 * step + step) := by
        simpa [Nat.add_mul, Nat.one_mul] using htie
      have hbounds : q0 * step ≤ mag ∧ mag < q0 * step + step := by
        unfold natDist at htie'
        by_cases h1 : mag ≥ q0 * step
        · by_cases h2 : mag ≥ q0 * step + step
          · simp only [h1, h2, ↓reduceIte] at htie'; omega
          · simp only [h1, h2, ↓reduceIte] at htie'; omega
        · by_cases h2 : mag ≥ q0 * step + step
          · omega
          · simp only [h1, h2, ↓reduceIte] at htie'; omega
      have h1 : q0 ≤ q := by
        by_cases h : q0 ≤ q
        · exact h
        · have : (q + 1) * step ≤ q0 * step := Nat.mul_le_mul_right step (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
      have h2 : q ≤ q0 := by
        by_cases h : q ≤ q0
        · exact h
        · have : (q0 + 1) * step ≤ q * step := Nat.mul_le_mul_right step (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
      omega
    subst hq0_eq
    rw [hq_dist, hq1_dist] at htie
    have hr_half : r = half := by omega
    rw [hq'_eq, hr_half]
    have hng : ¬ (half > half) := by omega
    by_cases hodd : q % 2 = 1
    · simp only [hng, decide_false, Bool.false_or, beq_self_eq_true, hodd, Bool.and_self, ↓reduceIte]
      omega
    · have hodd_b : (q % 2 == 1) = false := by simp only [beq_eq_false_iff_ne]; exact hodd
      simp only [hng, decide_false, Bool.false_or, beq_self_eq_true, hodd_b, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
      omega

/-! ## 7. E8: IEEE-754 non-negative finite bit-order isomorphism & subnormal carry -/

/-- Generic IEEE-754 non-negative finite decoding parameterized by fraction radix `B ≥ 1`
(for binary64, `B = 2^52`; for binary32, `B = 2^23`; for binary16, `B = 2^10`). -/
def decodeFloatUnit (B bits : Nat) : Nat :=
  let rawExp := bits / B
  let frac := bits % B
  if rawExp == 0 then frac
  else (B + frac) * 2 ^ (rawExp - 1)

/-- Decode a non-negative finite IEEE-754 binary64 bit pattern (`bits < 2047 * 2^52`) into
its exact mathematical value measured in subnormal ULPs (`2^-1074`). -/
def decodeF64Unit (bits : Nat) : Nat :=
  decodeFloatUnit (2 ^ 52) bits

/-- Generic IEEE-754 bit-step strict monotonicity across ALL fraction radices `B ≥ 1`
(including `0 -> min_subnormal`, `max_subnormal -> MIN_POSITIVE`, and every exponent bin!). -/
theorem e8_float_bit_step_strictly_increasing {B : Nat} (hBpos : 0 < B) (bits : Nat) :
    decodeFloatUnit B bits < decodeFloatUnit B (bits + 1) := by
  unfold decodeFloatUnit
  have hdiv : B * (bits / B) + bits % B = bits := Nat.div_add_mod bits B
  have hflt : bits % B < B := Nat.mod_lt bits hBpos
  by_cases htop : bits % B + 1 < B
  · have he1 : (bits + 1) / B = bits / B := by
      have : bits + 1 = B * (bits / B) + (bits % B + 1) := by omega
      rw [this, Nat.mul_add_div hBpos, Nat.div_eq_of_lt htop, Nat.add_zero]
    have hf1 : (bits + 1) % B = bits % B + 1 := by
      have : bits + 1 = B * (bits / B) + (bits % B + 1) := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt htop]
    dsimp only
    rw [he1, hf1]
    cases h : bits / B with
    | zero => simp only [beq_self_eq_true, ↓reduceIte]; omega
    | succ e' =>
      simp only [beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hpowPos : 0 < 2 ^ e' := Nat.pow_pos (by omega)
      have hlt : B + bits % B < B + (bits % B + 1) := by omega
      exact Nat.mul_lt_mul_of_pos_right hlt hpowPos
  · have hfeq : bits % B = B - 1 := by omega
    have hnext : bits + 1 = B * (bits / B + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have he1 : (bits + 1) / B = bits / B + 1 := by
      rw [hnext, Nat.mul_div_right _ hBpos]
    have hf1 : (bits + 1) % B = 0 := by
      rw [hnext, Nat.mul_mod_right]
    dsimp only
    rw [he1, hf1, hfeq]
    cases h : bits / B with
    | zero =>
      simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add, beq_iff_eq, Nat.one_ne_zero,
        Nat.add_zero, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      omega
    | succ e' =>
      simp only [beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.add_zero]
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e') 2, ← Nat.mul_assoc]
      have hpowPos : 0 < 2 ^ e' := Nat.pow_pos (by omega)
      have hlt : B + (B - 1) < B * 2 := by omega
      exact Nat.mul_lt_mul_of_pos_right hlt hpowPos

/-- E8 theorem (binary64 specialization): `decodeF64Unit` is strictly increasing at every
consecutive bit step, certifying `sig == 1 << 52` subnormal-to-normal carry (`exact_sum.rs:276`)
and `f64::from_bits(trunc_bits + 1)` outward bounds (`exact_sum.rs:332`). -/
theorem e8_ieee754_bit_step_strictly_increasing (bits : Nat) :
    decodeF64Unit bits < decodeF64Unit (bits + 1) :=
  e8_float_bit_step_strictly_increasing (Nat.pow_pos (by omega)) bits

theorem e8_ieee754_bit_order_isomorphism {a b : Nat} (hab : a < b) :
    decodeF64Unit a < decodeF64Unit b := by
  induction hab with
  | refl => exact e8_ieee754_bit_step_strictly_increasing a
  | step _ ih => exact Nat.lt_trans ih (e8_ieee754_bit_step_strictly_increasing _)

/-- Non-negative IEEE-754 binary64 value including `+inf` (`bits = 2047 * 2^52`). -/
inductive ExtendedF64 where
  | finite (ulps : Nat)
  | posInf
  deriving DecidableEq, Repr

/-- Exact non-negative binary64 decoder on `[0, 2047 * 2^52]` mapping finite bit patterns to
`.finite (decodeF64Unit bits)` and the `+inf` bit pattern (`2047 * 2^52`) to `.posInf`. -/
def decodeF64Ext (bits : Nat) : ExtendedF64 :=
  if bits < 2047 * 2 ^ 52 then .finite (decodeF64Unit bits) else .posInf

/-- Order on non-negative extended binary64 values (`finite u < posInf`). -/
def ExtendedF64.lt : ExtendedF64 → ExtendedF64 → Prop
  | .finite a, .finite b => a < b
  | .finite _, .posInf => True
  | .posInf, _ => False

/-- E8 extended-range theorem: `decodeF64Ext` is strictly increasing at every bit step in
`0 .. 2047 * 2^52`, including `f64::MAX` (`2047 * 2^52 - 1`) to `+inf` (`2047 * 2^52`),
certifying `f64::from_bits(trunc_bits + 1)` outward bracketing at the infinity boundary! -/
theorem e8_extended_bit_step_strictly_increasing {bits : Nat} (hfin : bits < 2047 * 2 ^ 52) :
    ExtendedF64.lt (decodeF64Ext bits) (decodeF64Ext (bits + 1)) := by
  unfold decodeF64Ext
  by_cases hnext : bits + 1 < 2047 * 2 ^ 52
  · simp only [hfin, hnext, ↓reduceIte, ExtendedF64.lt]
    exact e8_ieee754_bit_step_strictly_increasing bits
  · simp only [hfin, hnext, ↓reduceIte, ExtendedF64.lt]

theorem decodeF64Ext_of_normal {bits e f : Nat}
    (hfin : bits < 2047 * 2 ^ 52) (hdiv : bits / 2 ^ 52 = e + 1) (hmod : bits % 2 ^ 52 = f) :
    decodeF64Ext bits = .finite ((2 ^ 52 + f) * 2 ^ e) := by
  unfold decodeF64Ext decodeF64Unit decodeFloatUnit
  simp only [hfin, ↓reduceIte, hdiv, hmod, beq_iff_eq, Nat.add_one_ne_zero, Nat.add_sub_cancel]

/-- Explicit infinity-boundary witness: `trunc_bits = 2047 * 2^52 - 1` decodes to finite
`f64::MAX = (2^53 - 1) * 2^971` (i.e. `(2^53 - 1) * 2^2045` subnormal ULPs), and
`trunc_bits + 1 = 2047 * 2^52` decodes to `.posInf`. -/
theorem e8_f64_max_to_posInf_bracket :
    let maxFinBits := 2047 * 2 ^ 52 - 1
    decodeF64Ext maxFinBits = .finite ((2 ^ 53 - 1) * 2 ^ 2045) ∧
    decodeF64Ext (maxFinBits + 1) = .posInf := by
  intro maxFinBits
  have hlt : maxFinBits < 2047 * 2 ^ 52 := by unfold maxFinBits; decide
  have hge : ¬ (maxFinBits + 1 < 2047 * 2 ^ 52) := by unfold maxFinBits; decide
  have hdiv : maxFinBits / 2 ^ 52 = 2045 + 1 := by unfold maxFinBits; decide
  have hmod : maxFinBits % 2 ^ 52 = 2 ^ 52 - 1 := by unfold maxFinBits; decide
  have hman : 2 ^ 52 + (2 ^ 52 - 1) = 2 ^ 53 - 1 := by decide
  constructor
  · have hmul : (2 ^ 52 + (2 ^ 52 - 1)) * 2 ^ 2045 = (2 ^ 53 - 1) * 2 ^ 2045 :=
      hman ▸ rfl
    exact (decodeF64Ext_of_normal hlt hdiv hmod).trans (congrArg ExtendedF64.finite hmul)
  · unfold decodeF64Ext
    rw [if_neg hge]

theorem e8_subnormal_carry_and_overflow_tie_witnesses :
    let maxSub := 2 ^ 52 - 1
    let minPos := 2 ^ 52
    let maxSig := 2 ^ 53 - 1
    -- Subnormal-to-normal exact 1-ULP gap:
    decodeF64Unit maxSub + 1 = decodeF64Unit minPos ∧
    -- Overflow boundary (`shift = 2` for units of `2^969`: `1 ULP = 4`, `half ULP = 2`):
    -- `maxSig * 4 + 2` (exact half-ULP tie above odd `maxSig`) rounds UP to `2^53` (overflow -> +inf),
    -- while `maxSig * 4 + 1` (quarter-ULP) stays `maxSig` (`f64::MAX`)!
    roundShiftNE (maxSig * 4 + 2) 2 = 2 ^ 53 ∧
    roundShiftNE (maxSig * 4 + 1) 2 = maxSig := by
  decide

/-! ## 8. E9: exact two's-complement limb ordering (`impl Ord for ExactSum64`) -/

/-- Exact comparator matching `hce/src/exact_sum.rs:453-471`:
negative < non-negative; within the same sign class, unsigned word order matches signed order! -/
def cmpTwosComplement (W a b : Nat) : Ordering :=
  match isNegWord W a, isNegWord W b with
  | true, false => .lt
  | false, true => .gt
  | _, _ => compare a b

/-- E9 theorem: for ALL `W ≥ 1` and `a, b < 2^W`, `cmpTwosComplement W a b` matches exact
mathematical integer comparison `compare (toSigned W a) (toSigned W b)`! -/
theorem e9_twos_complement_ord_exact {W a b : Nat} (hW : 1 ≤ W)
    (ha : a < 2 ^ W) (hb : b < 2 ^ W) :
    cmpTwosComplement W a b = compare (toSigned W a) (toSigned W b) := by
  have hpow := pow_two_split hW
  unfold cmpTwosComplement isNegWord toSigned
  by_cases ha_lt : a < 2 ^ (W - 1) <;> by_cases hb_lt : b < 2 ^ (W - 1)
  · have hna : ¬ (2 ^ (W - 1) ≤ a) := by omega
    have hnb : ¬ (2 ^ (W - 1) ≤ b) := by omega
    simp only [ha_lt, hb_lt, hna, hnb, decide_false, ↓reduceIte, compare, Ord.compare,
      compareOfLessAndEq]
    by_cases h1 : a < b
    · have h1' : (a : Int) < (b : Int) := by omega
      simp only [h1, h1', ↓reduceIte]
    · by_cases h2 : a = b
      · subst h2; simp only [h1, Int.lt_irrefl, ↓reduceIte]
      · have h1' : ¬ ((a : Int) < (b : Int)) := by omega
        have h2' : ¬ ((a : Int) = (b : Int)) := by omega
        simp only [h1, h2, h1', h2', ↓reduceIte]
  · have hna : ¬ (2 ^ (W - 1) ≤ a) := by omega
    have hnb : 2 ^ (W - 1) ≤ b := by omega
    simp only [ha_lt, hb_lt, hna, hnb, decide_false, decide_true, ↓reduceIte, compare,
      Ord.compare, compareOfLessAndEq]
    have h1 : ¬ ((a : Int) < (b : Int) - ((2 ^ W : Nat) : Int)) := by omega
    have h2 : ¬ ((a : Int) = (b : Int) - ((2 ^ W : Nat) : Int)) := by omega
    simp only [h1, h2, ↓reduceIte]
  · have hna : 2 ^ (W - 1) ≤ a := by omega
    have hnb : ¬ (2 ^ (W - 1) ≤ b) := by omega
    simp only [ha_lt, hb_lt, hna, hnb, decide_false, decide_true, ↓reduceIte, compare,
      Ord.compare, compareOfLessAndEq]
    have h1 : (a : Int) - ((2 ^ W : Nat) : Int) < (b : Int) := by omega
    simp only [h1, ↓reduceIte]
  · have hna : 2 ^ (W - 1) ≤ a := by omega
    have hnb : 2 ^ (W - 1) ≤ b := by omega
    simp only [ha_lt, hb_lt, hna, hnb, decide_true, ↓reduceIte, compare, Ord.compare,
      compareOfLessAndEq]
    by_cases h1 : a < b
    · have h1' : (a : Int) - ((2 ^ W : Nat) : Int) < (b : Int) - ((2 ^ W : Nat) : Int) := by omega
      simp only [h1, h1', ↓reduceIte]
    · by_cases h2 : a = b
      · subst h2; simp only [h1, Int.lt_irrefl, ↓reduceIte]
      · have h1' : ¬ ((a : Int) - ((2 ^ W : Nat) : Int) < (b : Int) - ((2 ^ W : Nat) : Int)) := by omega
        have h2' : ¬ ((a : Int) - ((2 ^ W : Nat) : Int) = (b : Int) - ((2 ^ W : Nat) : Int)) := by omega
        simp only [h1, h2, h1', h2', ↓reduceIte]

/-! ## 9. E10: `ExactSum64` 68-limb layout arithmetic bounds theorem -/

def LIMBS : Nat := 68
def TOTAL_BITS : Nat := LIMBS * 64 -- 4352
def EXPONENT_BIAS : Int := 2148
def SUBNORMAL_LSB : Nat := 1074
def MAX_PROD_BITS : Nat := 4196

/-- E10 arithmetic bounds theorem (modeling the layout constants in `hce/src/exact_sum.rs:19-25`
and addend shift/placement bounds in `356-395` under the stated decoder assumptions):
For every pair of decoded mantissas and exponents satisfying `manA, manB < 2^53` and
`-1074 ≤ expA, expB ≤ 971`:
1. `manA * manB < 2^106 < 2^128` (fits in `u128`);
2. `0 ≤ expA + expB + 2148 ≤ 4090` (non-negative bit shift);
3. `word = shift / 64 ≤ 63`, so `word + 2 ≤ 65 < 68 = LIMBS` (all three placed limb indices
   `word`, `word + 1`, `word + 2` lie strictly below `LIMBS`);
4. `prod * 2^shift < 2^4196 < 2^4351 = 2^(TOTAL_BITS - 1)` (satisfies E4's `d < 2^(W - 1)`
   headroom premise with 155 guard bits). -/
theorem e10_exact_sum_68_limb_bounds_safe
    (manA manB : Nat) (expA expB : Int)
    (hmA : manA < 2 ^ 53) (hmB : manB < 2 ^ 53)
    (heA : -1074 ≤ expA ∧ expA ≤ 971) (heB : -1074 ≤ expB ∧ expB ≤ 971) :
    let prod := manA * manB
    let shiftInt := expA + expB + EXPONENT_BIAS
    let shift := shiftInt.toNat
    prod < 2 ^ 106 ∧
    prod < 2 ^ 128 ∧
    0 ≤ shiftInt ∧ shift ≤ 4090 ∧
    shift / 64 + 2 < LIMBS ∧
    prod * 2 ^ shift < 2 ^ MAX_PROD_BITS ∧
    prod * 2 ^ shift < 2 ^ (TOTAL_BITS - 1) := by
  intro prod shiftInt shift
  have hprod106 : prod < 2 ^ 106 := by
    have h1 : manA * manB < 2 ^ 53 * 2 ^ 53 := by
      have hle : manA * manB ≤ (2 ^ 53 - 1) * (2 ^ 53 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hlt : (2 ^ 53 - 1) * (2 ^ 53 - 1) < 2 ^ 53 * 2 ^ 53 := by decide
      exact Nat.lt_of_le_of_lt hle hlt
    have hpow : 2 ^ 53 * 2 ^ 53 = 2 ^ 106 := by decide
    omega
  have hprod128 : prod < 2 ^ 128 := by
    have : 2 ^ 106 ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsh0 : 0 ≤ shiftInt := by unfold shiftInt EXPONENT_BIAS; omega
  have hshLe : shift ≤ 4090 := by unfold shift shiftInt EXPONENT_BIAS; omega
  have hword : shift / 64 + 2 < LIMBS := by unfold LIMBS; omega
  have h2pos : 0 < 2 := by omega
  let maxSh : Nat := 4090
  have hpow1 : 2 ^ shift ≤ 2 ^ maxSh := Nat.pow_le_pow_right h2pos hshLe
  have hstep1 : prod * 2 ^ shift < 2 ^ 106 * 2 ^ shift :=
    Nat.mul_lt_mul_of_pos_right hprod106 (Nat.pow_pos h2pos)
  have hstep2 : 2 ^ 106 * 2 ^ shift ≤ 2 ^ 106 * 2 ^ maxSh :=
    Nat.mul_le_mul_left _ hpow1
  have hstep3 : 2 ^ 106 * 2 ^ maxSh = 2 ^ (106 + maxSh) := (Nat.pow_add 2 106 maxSh).symm
  have hprod4196 : prod * 2 ^ shift < 2 ^ MAX_PROD_BITS := by
    have h4196_le : 106 + maxSh ≤ MAX_PROD_BITS := by unfold maxSh MAX_PROD_BITS; omega
    have hstep4 : 2 ^ (106 + maxSh) ≤ 2 ^ MAX_PROD_BITS := Nat.pow_le_pow_right h2pos h4196_le
    exact Nat.lt_of_lt_of_le hstep1 (Nat.le_trans hstep2 (by rw [hstep3]; exact hstep4))
  have hhead : prod * 2 ^ shift < 2 ^ (TOTAL_BITS - 1) := by
    have h4196 : 106 + maxSh ≤ TOTAL_BITS - 1 := by unfold maxSh TOTAL_BITS LIMBS; omega
    have hstep4 : 2 ^ (106 + maxSh) ≤ 2 ^ (TOTAL_BITS - 1) := Nat.pow_le_pow_right h2pos h4196
    exact Nat.lt_of_lt_of_le hstep1 (Nat.le_trans hstep2 (by rw [hstep3]; exact hstep4))
  exact ⟨hprod106, hprod128, hsh0, hshLe, hword, hprod4196, hhead⟩

/-! ## 10. Exhaustive finite controls (`#guard`) -/

-- Exhaustively verify `addPosChecked`, `subPosChecked`, `negateChecked`, and
-- `cmpTwosComplement` across ALL `256` states of `W = 8` (`[-128, 127]`) and small addends `d < 128`.
#guard (List.range 256).all fun u =>
  (List.range 128).all fun d =>
    match addPosChecked 8 u d with
    | some next => toSigned 8 next == toSigned 8 u + (d : Int)
    | none => toSigned 8 u + (d : Int) > 127

#guard (List.range 256).all fun u =>
  (List.range 128).all fun d =>
    match subPosChecked 8 u d with
    | some next => toSigned 8 next == toSigned 8 u - (d : Int)
    | none => toSigned 8 u - (d : Int) < -128

#guard (List.range 256).all fun u =>
  match negateChecked 8 u with
  | some next => toSigned 8 next == -toSigned 8 u
  | none => toSigned 8 u == -128

#guard (List.range 256).all fun a =>
  (List.range 256).all fun b =>
    cmpTwosComplement 8 a b == compare (toSigned 8 a) (toSigned 8 b)

end ExactSum

#print axioms ExactSum.e1_float_order_dependence_and_catastrophic_cancellation
#print axioms ExactSum.e1_binary64_scale_cancellation
#print axioms ExactSum.e2_kahan_compensated_summation_fails
#print axioms ExactSum.e3_double_rounding_80bit_to_64bit_fails
#print axioms ExactSum.e4_sign_flip_check_fails_for_large_addend
#print axioms ExactSum.e4_addPosChecked_exact_of_small_addend
#print axioms ExactSum.e4_subPosChecked_exact_of_small_addend
#print axioms ExactSum.e5_negateChecked_exact
#print axioms ExactSum.e6_extremal_and_narrow_guard_order_dependence
#print axioms ExactSum.e6_delta_staging_capacity_exact
#print axioms ExactSum.e7_bit_predicate_eq_roundShiftNE
#print axioms ExactSum.e7_round_sticky_exact_nearest_even
#print axioms ExactSum.e8_ieee754_bit_step_strictly_increasing
#print axioms ExactSum.e8_ieee754_bit_order_isomorphism
#print axioms ExactSum.e8_extended_bit_step_strictly_increasing
#print axioms ExactSum.e8_f64_max_to_posInf_bracket
#print axioms ExactSum.e8_subnormal_carry_and_overflow_tie_witnesses
#print axioms ExactSum.e9_twos_complement_ord_exact
#print axioms ExactSum.e10_exact_sum_68_limb_bounds_safe
