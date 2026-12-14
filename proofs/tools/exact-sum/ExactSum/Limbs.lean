import ExactSum

/-!
# Multi-limb `[u64; 68]` refinement for `hce/src/exact_sum.rs`

Bridges the bit-vector / fixed-width integer model in `ExactSum.lean` down to
the actual radix-`2^64` little-endian limb algorithms in `hce/src/exact_sum.rs`:

1. `evalLimbs_lt_pow`: radix-`R` little-endian limb evaluation and range bound.
2. `limbAdd_exact` and `limbAdd_mod_eq`: ripple-carry addition (`exact_sum.rs:155-175`).
3. `limbSub_exact`: ripple-borrow subtraction (`exact_sum.rs:178-198`).
4. `limbNeg_exact` and `limbNeg_mod_eq`: two's-complement limb negation (`exact_sum.rs:201-214`, `434-450`).
5. `splitShiftedDouble_exact` and `evalLimbs_placed_double`: exact 3-limb split `(w0, w1, w2)`
   of `u128 << rem` placed at `word = shift / 64` (`exact_sum.rs:369-385`).
6. `anyBitBelow_iff_mod_ne_zero` and `extractBits_exact`: exact total bit-range predicates
   matching `exact_sum.rs:512-544` within Rust's bounds (`bit_index ≤ 64 * LIMBS = 4352`
   for `any_bit_below`; `lsb < 64 * LIMBS = 4352` and `1 ≤ width ≤ 64` for `extract_bits`).
7. `cmpLimbsRev_exact`: MSB-to-LSB lexicographic limb ordering equals unsigned value order
   (`exact_sum.rs:461-467`).
8. `to_f64_bounds_derived_bracket` and `to_f64_bounds_tight_bracket`: derived 1-ULP outward
   bracketing for the positive-magnitude encoding branch (`2^msb ≤ mag < 2^(msb + 1)`,
   `msb < 3172`, `exact_sum.rs:308-334`) across subnormal, normal, and `f64::MAX -> +inf`
   (`decodeF64Ext`), plus a conditional finite-endpoint helper.
-/

namespace ExactSum.Limbs

/-! ## 1. Radix-`R` little-endian limb representation -/

/-- Value of a little-endian limb list in base `R` (`R = 2^64` for `u64` limbs). -/
def evalLimbs (R : Nat) : List Nat → Nat
  | [] => 0
  | w :: ws => w + R * evalLimbs R ws

/-- Every limb lies strictly below base `R`. -/
def LimbsValid (R : Nat) (ws : List Nat) : Prop :=
  ∀ w ∈ ws, w < R

theorem evalLimbs_append (R : Nat) (xs ys : List Nat) :
    evalLimbs R (xs ++ ys) = evalLimbs R xs + R ^ xs.length * evalLimbs R ys := by
  induction xs with
  | nil => simp [evalLimbs]
  | cons x tl ih =>
    simp only [List.cons_append, evalLimbs, List.length_cons, ih, Nat.mul_add, Nat.pow_succ]
    have h1 : R * (R ^ tl.length * evalLimbs R ys) = R ^ tl.length * R * evalLimbs R ys := by
      rw [← Nat.mul_assoc, Nat.mul_comm R (R ^ tl.length)]
    omega

theorem evalLimbs_replicate_zero (R n : Nat) :
    evalLimbs R (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, evalLimbs, ih]

theorem evalLimbs_lt_pow {R : Nat} (ws : List Nat) (hv : LimbsValid R ws) :
    evalLimbs R ws < R ^ ws.length := by
  induction ws with
  | nil => simp [evalLimbs]
  | cons w tl ih =>
    have hw : w < R := hv w (by simp)
    have htl : evalLimbs R tl < R ^ tl.length := ih (fun x hx => hv x (List.mem_cons_of_mem w hx))
    simp only [evalLimbs, List.length_cons, Nat.pow_succ]
    have hmul : R * evalLimbs R tl + R ≤ R * R ^ tl.length := by
      have hle : evalLimbs R tl + 1 ≤ R ^ tl.length := htl
      have := Nat.mul_le_mul_left R hle
      simpa [Nat.mul_add, Nat.mul_one] using this
    rw [Nat.mul_comm (R ^ tl.length) R]
    omega

/-! ## 2. Exact ripple-carry addition (`limbAdd`) -/

def limbAdd (R : Nat) : List Nat → List Nat → Nat → List Nat × Nat
  | [], _, c => ([], c)
  | _, [], c => ([], c)
  | a :: as, b :: bs, c =>
    let s := a + b + c
    let (rest, cOut) := limbAdd R as bs (s / R)
    (s % R :: rest, cOut)

/-- Ripple-carry addition refinement (`exact_sum.rs:155-175`):
output limbs are valid, match input length, output carry is `≤ 1`, and
`evalLimbs R out + R^n * carryOut = evalLimbs R a + evalLimbs R b + carryIn`. -/
theorem limbAdd_exact {R : Nat} (hR : 1 ≤ R) :
    ∀ (a b : List Nat) (c : Nat),
      a.length = b.length →
      LimbsValid R a → LimbsValid R b → c ≤ 1 →
      let res := limbAdd R a b c
      LimbsValid R res.1 ∧ res.1.length = a.length ∧ res.2 ≤ 1 ∧
      evalLimbs R res.1 + R ^ a.length * res.2 = evalLimbs R a + evalLimbs R b + c
  | [], [], c, _, _, _, hc => by
    simp [limbAdd, LimbsValid, evalLimbs, hc]
  | [], _ :: _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | a :: as, b :: bs, c, hlen, hva, hvb, hc => by
    have hRpos : 0 < R := by omega
    have hlen' : as.length = bs.length := by simpa using hlen
    have ha : a < R := hva a (by simp)
    have hb : b < R := hvb b (by simp)
    have hvas : LimbsValid R as := fun x hx => hva x (List.mem_cons_of_mem a hx)
    have hvbs : LimbsValid R bs := fun x hx => hvb x (List.mem_cons_of_mem b hx)
    have hcNext : (a + b + c) / R ≤ 1 := by
      have hlt : a + b + c < 2 * R := by omega
      exact Nat.le_of_lt_succ (by
        rw [Nat.div_lt_iff_lt_mul hRpos]
        omega)
    have ih := limbAdd_exact hR as bs ((a + b + c) / R) hlen' hvas hvbs hcNext
    simp only [limbAdd]
    cases hrec : limbAdd R as bs ((a + b + c) / R) with
    | mk rest cOut =>
      rw [hrec] at ih
      rcases ih with ⟨hvRest, hlenRest, hcOut, hevalRest⟩
      refine ⟨?_, ?_, hcOut, ?_⟩
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hmem
        · exact Nat.mod_lt _ hRpos
        · exact hvRest w hmem
      · simp [hlenRest]
      · simp only [evalLimbs, List.length_cons, Nat.pow_succ]
        have hdiv : R * ((a + b + c) / R) + (a + b + c) % R = a + b + c :=
          Nat.div_add_mod (a + b + c) R
        have hmul : R ^ as.length * R * cOut = R * (R ^ as.length * cOut) := by
          rw [Nat.mul_comm (R ^ as.length) R, Nat.mul_assoc]
        have hstep : R * (evalLimbs R rest + R ^ as.length * cOut) =
            R * (evalLimbs R as + evalLimbs R bs + (a + b + c) / R) :=
          congrArg (R * ·) hevalRest
        simp only [Nat.mul_add] at hstep
        omega

/-- Wrapping mod-`R^n` corollary of `limbAdd_exact`. -/
theorem limbAdd_mod_eq {R : Nat} (hR : 1 ≤ R) (a b : List Nat)
    (hlen : a.length = b.length) (hva : LimbsValid R a) (hvb : LimbsValid R b) :
    evalLimbs R (limbAdd R a b 0).1 = (evalLimbs R a + evalLimbs R b) % (R ^ a.length) := by
  have hRpos : 0 < R := by omega
  rcases limbAdd_exact hR a b 0 hlen hva hvb (Nat.zero_le 1) with ⟨hv, hl, _, heval⟩
  have hlt : evalLimbs R (limbAdd R a b 0).1 < R ^ a.length := by
    rw [← hl]; exact evalLimbs_lt_pow _ hv
  have hsum : evalLimbs R a + evalLimbs R b =
      evalLimbs R (limbAdd R a b 0).1 + R ^ a.length * (limbAdd R a b 0).2 := by omega
  rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-! ## 3. Exact ripple-borrow subtraction (`limbSub`) -/

def limbSub (R : Nat) : List Nat → List Nat → Nat → List Nat × Nat
  | [], _, br => ([], br)
  | _, [], br => ([], br)
  | a :: as, b :: bs, br =>
    let (d, br') := if b + br ≤ a then (a - (b + br), 0) else (R + a - (b + br), 1)
    let (rest, brOut) := limbSub R as bs br'
    (d :: rest, brOut)

/-- Ripple-borrow subtraction refinement (`exact_sum.rs:178-198`):
`evalLimbs R out + evalLimbs R b + brIn = evalLimbs R a + R^n * brOut`. -/
theorem limbSub_exact {R : Nat} (hR : 1 ≤ R) :
    ∀ (a b : List Nat) (br : Nat),
      a.length = b.length →
      LimbsValid R a → LimbsValid R b → br ≤ 1 →
      let res := limbSub R a b br
      LimbsValid R res.1 ∧ res.1.length = a.length ∧ res.2 ≤ 1 ∧
      evalLimbs R res.1 + evalLimbs R b + br = evalLimbs R a + R ^ a.length * res.2
  | [], [], br, _, _, _, hbr => by
    simp [limbSub, LimbsValid, evalLimbs, hbr]
  | [], _ :: _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | a :: as, b :: bs, br, hlen, hva, hvb, hbr => by
    have hlen' : as.length = bs.length := by simpa using hlen
    have ha : a < R := hva a (by simp)
    have hb : b < R := hvb b (by simp)
    have hvas : LimbsValid R as := fun x hx => hva x (List.mem_cons_of_mem a hx)
    have hvbs : LimbsValid R bs := fun x hx => hvb x (List.mem_cons_of_mem b hx)
    by_cases hle : b + br ≤ a
    · have ih := limbSub_exact hR as bs 0 hlen' hvas hvbs (Nat.zero_le 1)
      simp only [limbSub, hle, ↓reduceIte]
      cases hrec : limbSub R as bs 0 with
      | mk rest brOut =>
        rw [hrec] at ih
        rcases ih with ⟨hvRest, hlenRest, hbrOut, hevalRest⟩
        refine ⟨?_, ?_, hbrOut, ?_⟩
        · intro w hw
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hmem
          · omega
          · exact hvRest w hmem
        · simp [hlenRest]
        · simp only [evalLimbs, List.length_cons, Nat.pow_succ]
          have hmul : R ^ as.length * R * brOut = R * (R ^ as.length * brOut) := by
            rw [Nat.mul_comm (R ^ as.length) R, Nat.mul_assoc]
          have hstep : R * (evalLimbs R rest + evalLimbs R bs + 0) =
              R * (evalLimbs R as + R ^ as.length * brOut) :=
            congrArg (R * ·) hevalRest
          simp only [Nat.mul_add, Nat.add_zero] at hstep
          omega
    · have ih := limbSub_exact hR as bs 1 hlen' hvas hvbs (Nat.le_refl 1)
      simp only [limbSub, hle, ↓reduceIte]
      cases hrec : limbSub R as bs 1 with
      | mk rest brOut =>
        rw [hrec] at ih
        rcases ih with ⟨hvRest, hlenRest, hbrOut, hevalRest⟩
        refine ⟨?_, ?_, hbrOut, ?_⟩
        · intro w hw
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hmem
          · omega
          · exact hvRest w hmem
        · simp [hlenRest]
        · simp only [evalLimbs, List.length_cons, Nat.pow_succ]
          have hmul : R ^ as.length * R * brOut = R * (R ^ as.length * brOut) := by
            rw [Nat.mul_comm (R ^ as.length) R, Nat.mul_assoc]
          have hstep : R * (evalLimbs R rest + evalLimbs R bs + 1) =
              R * (evalLimbs R as + R ^ as.length * brOut) :=
            congrArg (R * ·) hevalRest
          simp only [Nat.mul_add, Nat.mul_one] at hstep
          omega

/-! ## 4. Exact two's-complement limb negation (`limbNeg`) -/

def limbNeg (R : Nat) : List Nat → Nat → List Nat × Nat
  | [], c => ([], c)
  | a :: as, c =>
    let s := (R - 1 - a) + c
    let (rest, cOut) := limbNeg R as (s / R)
    (s % R :: rest, cOut)

/-- Two's-complement limb negation refinement (`exact_sum.rs:201-214`, `434-450`):
`evalLimbs R out + evalLimbs R a + R^n * carryOut = (R^n - 1) + carryIn`. -/
theorem limbNeg_exact {R : Nat} (hR : 1 ≤ R) :
    ∀ (a : List Nat) (c : Nat),
      LimbsValid R a → c ≤ 1 →
      let res := limbNeg R a c
      LimbsValid R res.1 ∧ res.1.length = a.length ∧ res.2 ≤ 1 ∧
      evalLimbs R res.1 + evalLimbs R a + R ^ a.length * res.2 = (R ^ a.length - 1) + c
  | [], c, _, hc => by
    simp [limbNeg, LimbsValid, evalLimbs, hc]
  | a :: as, c, hva, hc => by
    have hRpos : 0 < R := by omega
    have ha : a < R := hva a (by simp)
    have hvas : LimbsValid R as := fun x hx => hva x (List.mem_cons_of_mem a hx)
    have hcNext : (R - 1 - a + c) / R ≤ 1 := by
      have : R - 1 - a + c < 2 * R := by omega
      exact Nat.le_of_lt_succ (by rw [Nat.div_lt_iff_lt_mul hRpos]; omega)
    have ih := limbNeg_exact hR as ((R - 1 - a + c) / R) hvas hcNext
    simp only [limbNeg]
    cases hrec : limbNeg R as ((R - 1 - a + c) / R) with
    | mk rest cOut =>
      rw [hrec] at ih
      rcases ih with ⟨hvRest, hlenRest, hcOut, hevalRest⟩
      refine ⟨?_, ?_, hcOut, ?_⟩
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hmem
        · exact Nat.mod_lt _ hRpos
        · exact hvRest w hmem
      · simp [hlenRest]
      · simp only [evalLimbs, List.length_cons, Nat.pow_succ]
        have hdiv : R * ((R - 1 - a + c) / R) + (R - 1 - a + c) % R = R - 1 - a + c :=
          Nat.div_add_mod (R - 1 - a + c) R
        have hpowPos : 1 ≤ R ^ as.length := Nat.pow_pos hRpos
        have hmul : R ^ as.length * R * cOut = R * (R ^ as.length * cOut) := by
          rw [Nat.mul_comm (R ^ as.length) R, Nat.mul_assoc]
        have hstep : R * (evalLimbs R rest + evalLimbs R as + R ^ as.length * cOut) =
            R * (R ^ as.length - 1 + (R - 1 - a + c) / R) :=
          congrArg (R * ·) hevalRest
        have hsub : R * (R ^ as.length - 1) + R = R * R ^ as.length := by
          have : (R ^ as.length - 1) + 1 = R ^ as.length := by omega
          calc
            R * (R ^ as.length - 1) + R = R * (R ^ as.length - 1) + R * 1 := by rw [Nat.mul_one]
            _ = R * ((R ^ as.length - 1) + 1) := (Nat.mul_add _ _ _).symm
            _ = R * R ^ as.length := by rw [this]
        have hpow_comm : R ^ as.length * R = R * R ^ as.length := Nat.mul_comm _ _
        simp only [Nat.mul_add] at hstep
        omega

/-- Mod-`R^n` corollary: `limbNeg R a 1` equals `(R^n - evalLimbs R a) % R^n`, proving the
wrapping two's-complement intermediate used by checked negation (for signed-minimum
`-2^(W - 1)` rejection in `ExactSum.negateChecked`, see `e5_negateChecked_exact`). -/
theorem limbNeg_mod_eq {R : Nat} (hR : 1 ≤ R) (a : List Nat) (hva : LimbsValid R a) :
    evalLimbs R (limbNeg R a 1).1 = (R ^ a.length - evalLimbs R a) % (R ^ a.length) := by
  have hRpos : 0 < R := by omega
  have hpowPos : 1 ≤ R ^ a.length := Nat.pow_pos hRpos
  rcases limbNeg_exact hR a 1 hva (Nat.le_refl 1) with ⟨hv, hl, _, heval⟩
  have hlt_a : evalLimbs R a < R ^ a.length := evalLimbs_lt_pow a hva
  have hlt_res : evalLimbs R (limbNeg R a 1).1 < R ^ a.length := by
    rw [← hl]; exact evalLimbs_lt_pow _ hv
  have htot : evalLimbs R (limbNeg R a 1).1 + evalLimbs R a + R ^ a.length * (limbNeg R a 1).2 =
      R ^ a.length := by omega
  by_cases h0 : evalLimbs R a = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self]
    by_cases hc : (limbNeg R a 1).2 = 0
    · rw [hc, Nat.mul_zero] at htot; omega
    · have hc1 : 1 ≤ (limbNeg R a 1).2 := by omega
      have : R ^ a.length * 1 ≤ R ^ a.length * (limbNeg R a 1).2 := Nat.mul_le_mul_left _ hc1
      omega
  · have hc0 : (limbNeg R a 1).2 = 0 := by
      by_cases hc : (limbNeg R a 1).2 = 0
      · exact hc
      · have hc1 : 1 ≤ (limbNeg R a 1).2 := by omega
        have : R ^ a.length * 1 ≤ R ^ a.length * (limbNeg R a 1).2 := Nat.mul_le_mul_left _ hc1
        omega
    rw [hc0, Nat.mul_zero, Nat.add_zero] at htot
    have hsub : R ^ a.length - evalLimbs R a = evalLimbs R (limbNeg R a 1).1 := by omega
    rw [hsub, Nat.mod_eq_of_lt hlt_res]

/-! ## 5. Exact 3-limb split of `u128 << rem` (`exact_sum.rs:369-385`) -/

/-- Generic 3-limb split of a `2W`-bit unsigned magnitude `mag < 2^(2W)` shifted left by
`rem < W`, mirroring `exact_sum.rs:371-381` (`W = 64` for `u64` / `u128`). -/
def splitShiftedDouble (W mag rem : Nat) : Nat × Nat × Nat :=
  let B := 2 ^ W
  let w0 := ((mag % B) * 2 ^ rem) % B
  let w1 :=
    if rem == 0 then (mag / B) % B
    else (mag / 2 ^ (W - rem)) % B
  let w2 :=
    if rem == 0 then 0
    else (mag / 2 ^ (2 * W - rem)) % B
  (w0, w1, w2)

/-- Exact 3-limb split theorem (`exact_sum.rs:369-385`):
for ANY limb width `W ≥ 1`, `mag < 2^(2W)`, and `rem < W`:
1. All three limbs `(w0, w1, w2)` are strictly `< 2^W`,
2. `w0 + 2^W * w1 + 2^(2W) * w2 = mag * 2^rem`! -/
theorem splitShiftedDouble_exact {W mag rem : Nat}
    (hmag : mag < 2 ^ (2 * W)) (hrem : rem < W) :
    let (w0, w1, w2) := splitShiftedDouble W mag rem
    w0 < 2 ^ W ∧ w1 < 2 ^ W ∧ w2 < 2 ^ W ∧
    w0 + 2 ^ W * w1 + 2 ^ (2 * W) * w2 = mag * 2 ^ rem := by
  have hBpos : 0 < 2 ^ W := Nat.pow_pos (by omega)
  have h2W : 2 ^ (2 * W) = 2 ^ W * 2 ^ W := by
    have : 2 * W = W + W := by omega
    rw [this, Nat.pow_add]
  unfold splitShiftedDouble
  dsimp only
  by_cases h0 : rem = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, Nat.pow_zero, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
    have hq : mag / 2 ^ W < 2 ^ W := by
      rw [Nat.div_lt_iff_lt_mul hBpos, ← h2W]; exact hmag
    refine ⟨Nat.mod_lt _ hBpos, Nat.mod_lt _ hBpos, hBpos, ?_⟩
    rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hBpos), Nat.mod_eq_of_lt hq]
    have hdiv := Nat.div_add_mod mag (2 ^ W)
    omega
  · have hne : (rem == 0) = false := by simp [h0]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine ⟨Nat.mod_lt _ hBpos, Nat.mod_lt _ hBpos, Nat.mod_lt _ hBpos, ?_⟩
    -- Express `w0, w1, w2` directly as base-`2^W` digits of `X = mag * 2^rem < 2^(3W)`!
    let X := mag * 2 ^ rem
    have hshift1 : 2 ^ W = 2 ^ (W - rem) * 2 ^ rem := by
      rw [← Nat.pow_add]; congr 1; omega
    have hshift2 : 2 ^ (2 * W) = 2 ^ (2 * W - rem) * 2 ^ rem := by
      rw [← Nat.pow_add]; congr 1; omega
    have hremPos : 0 < 2 ^ rem := Nat.pow_pos (by omega)
    have hw0 : ((mag % 2 ^ W) * 2 ^ rem) % 2 ^ W = X % 2 ^ W := by
      change ((mag % 2 ^ W) * 2 ^ rem) % 2 ^ W = (mag * 2 ^ rem) % 2 ^ W
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hw1 : (mag / 2 ^ (W - rem)) % 2 ^ W = (X / 2 ^ W) % 2 ^ W := by
      have hdiv : X / 2 ^ W = mag / 2 ^ (W - rem) := by
        change (mag * 2 ^ rem) / 2 ^ W = mag / 2 ^ (W - rem)
        rw [hshift1, Nat.mul_div_mul_right _ _ hremPos]
      rw [hdiv]
    have hw2 : (mag / 2 ^ (2 * W - rem)) % 2 ^ W = X / 2 ^ (2 * W) := by
      have hdiv : X / 2 ^ (2 * W) = mag / 2 ^ (2 * W - rem) := by
        change (mag * 2 ^ rem) / 2 ^ (2 * W) = mag / 2 ^ (2 * W - rem)
        rw [hshift2, Nat.mul_div_mul_right _ _ hremPos]
      have hlt : mag / 2 ^ (2 * W - rem) < 2 ^ W := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
        have hpow_lt : 2 ^ (2 * W) ≤ 2 ^ W * 2 ^ (2 * W - rem) := by
          rw [← Nat.pow_add]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.lt_of_lt_of_le hmag hpow_lt
      rw [hdiv, Nat.mod_eq_of_lt hlt]
    rw [hw0, hw1, hw2]
    have h1 : 2 ^ W * (X / 2 ^ W) + X % 2 ^ W = X := Nat.div_add_mod X (2 ^ W)
    have h2 : 2 ^ W * ((X / 2 ^ W) / 2 ^ W) + (X / 2 ^ W) % 2 ^ W = X / 2 ^ W :=
      Nat.div_add_mod (X / 2 ^ W) (2 ^ W)
    have h3 : (X / 2 ^ W) / 2 ^ W = X / 2 ^ (2 * W) := by
      rw [Nat.div_div_eq_div_mul, ← h2W]
    rw [h3] at h2
    have hstep : 2 ^ W * (2 ^ W * (X / 2 ^ (2 * W)) + (X / 2 ^ W) % 2 ^ W) = 2 ^ W * (X / 2 ^ W) :=
      congrArg (2 ^ W * ·) h2
    rw [Nat.mul_add, ← Nat.mul_assoc, ← h2W] at hstep
    omega

/-- Placing `[w0, w1, w2]` at limb index `word = shift / W` represents `mag * 2^shift` exactly! -/
theorem evalLimbs_placed_double {W mag shift : Nat} (hW : 1 ≤ W) (hmag : mag < 2 ^ (2 * W)) :
    let (w0, w1, w2) := splitShiftedDouble W mag (shift % W)
    evalLimbs (2 ^ W) (List.replicate (shift / W) 0 ++ [w0, w1, w2]) = mag * 2 ^ shift := by
  have hWpos : 0 < W := by omega
  have hrem : shift % W < W := Nat.mod_lt shift hWpos
  have hsp := splitShiftedDouble_exact hmag hrem
  cases hpair : splitShiftedDouble W mag (shift % W) with
  | mk w0 rest =>
    cases rest with
    | mk w1 w2 =>
      rw [hpair] at hsp
      dsimp only
      rw [evalLimbs_append, evalLimbs_replicate_zero, Nat.zero_add, List.length_replicate]
      simp only [evalLimbs, Nat.mul_zero, Nat.add_zero]
      have h2W : 2 ^ (2 * W) = 2 ^ W * 2 ^ W := by
        have : 2 * W = W + W := by omega
        rw [this, Nat.pow_add]
      have hinner : w0 + 2 ^ W * (w1 + 2 ^ W * w2) = mag * 2 ^ (shift % W) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, ← h2W, ← Nat.add_assoc]
        exact hsp.2.2.2
      rw [hinner]
      have hpow : (2 ^ W) ^ (shift / W) = 2 ^ (W * (shift / W)) := (Nat.pow_mul 2 W (shift / W)).symm
      rw [hpow, Nat.mul_comm (2 ^ (W * (shift / W))), Nat.mul_assoc, ← Nat.pow_add]
      have hdiv : W * (shift / W) + shift % W = shift := Nat.div_add_mod shift W
      rw [Nat.add_comm (shift % W), hdiv]

/-! ## 6. Exact bit predicates (`anyBitBelowLimbs`, `extractBitsLimbs`) -/

/-- Exact total recursive model of `any_bit_below` (`exact_sum.rs:512-527`):
true iff any bit strictly below `idx` is set in `limbs` (radix `2^W`).
Matches Rust's `any_bit_below` on in-bounds calls `idx ≤ W * limbs.length`
(`bit_index ≤ 4352` for `[u64; 68]`; for `idx > 4352`, Rust may panic on `limbs[word]`
when the prefix scan finds no earlier nonzero limb). -/
def anyBitBelowLimbs (W : Nat) : List Nat → Nat → Bool
  | [], _ => false
  | w :: ws, idx =>
    if idx < W then
      decide (w % 2 ^ idx ≠ 0)
    else
      decide (w ≠ 0) || anyBitBelowLimbs W ws (idx - W)

/-- Exact total arithmetic theorem for `anyBitBelowLimbs` (matching Rust `any_bit_below` at
`exact_sum.rs:512-527` whenever `idx ≤ W * limbs.length`, i.e., `bit_index ≤ 4352` for 68 limbs):
`anyBitBelowLimbs W limbs idx = true ↔ evalLimbs (2^W) limbs % 2^idx ≠ 0`. -/
theorem anyBitBelow_iff_mod_ne_zero {W : Nat} (hW : 1 ≤ W) :
    ∀ (limbs : List Nat) (idx : Nat),
      LimbsValid (2 ^ W) limbs →
      (anyBitBelowLimbs W limbs idx = true ↔ evalLimbs (2 ^ W) limbs % 2 ^ idx ≠ 0)
  | [], idx, _ => by
    simp [anyBitBelowLimbs, evalLimbs]
  | w :: ws, idx, hv => by
    have hw : w < 2 ^ W := hv w (by simp)
    have hvs : LimbsValid (2 ^ W) ws := fun x hx => hv x (List.mem_cons_of_mem w hx)
    simp only [anyBitBelowLimbs, evalLimbs]
    by_cases hlt : idx < W
    · simp only [hlt, ↓reduceIte, decide_eq_true_eq]
      have hdvd : 2 ^ idx ∣ 2 ^ W := Nat.pow_dvd_pow 2 (by omega)
      rcases hdvd with ⟨k, hk⟩
      rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    · simp only [hlt, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
        anyBitBelow_iff_mod_ne_zero hW ws (idx - W) hvs]
      have hpow : 2 ^ idx = 2 ^ W * 2 ^ (idx - W) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpow]
      have hmod : (w + 2 ^ W * evalLimbs (2 ^ W) ws) % (2 ^ W * 2 ^ (idx - W)) =
          w + 2 ^ W * (evalLimbs (2 ^ W) ws % 2 ^ (idx - W)) := by
        have hBpos : 0 < 2 ^ W := Nat.pow_pos (by omega)
        have hKpos : 0 < 2 ^ (idx - W) := Nat.pow_pos (by omega)
        have hdiv := Nat.div_add_mod (evalLimbs (2 ^ W) ws) (2 ^ (idx - W))
        have hremLt := Nat.mod_lt (evalLimbs (2 ^ W) ws) hKpos
        have hdecomp : w + 2 ^ W * evalLimbs (2 ^ W) ws =
            (w + 2 ^ W * (evalLimbs (2 ^ W) ws % 2 ^ (idx - W))) +
            (2 ^ W * 2 ^ (idx - W)) * (evalLimbs (2 ^ W) ws / 2 ^ (idx - W)) := by
          have h1 : 2 ^ W * evalLimbs (2 ^ W) ws =
              2 ^ W * (2 ^ (idx - W) * (evalLimbs (2 ^ W) ws / 2 ^ (idx - W)) +
                evalLimbs (2 ^ W) ws % 2 ^ (idx - W)) :=
            congrArg (2 ^ W * ·) hdiv.symm
          rw [Nat.mul_add, ← Nat.mul_assoc] at h1
          omega
        have hlt_rem : w + 2 ^ W * (evalLimbs (2 ^ W) ws % 2 ^ (idx - W)) <
            2 ^ W * 2 ^ (idx - W) := by
          have h1 : evalLimbs (2 ^ W) ws % 2 ^ (idx - W) + 1 ≤ 2 ^ (idx - W) := hremLt
          have h2 := Nat.mul_le_mul_left (2 ^ W) h1
          rw [Nat.mul_add, Nat.mul_one] at h2
          omega
        rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_rem]
      rw [hmod]
      have hBpos : 0 < 2 ^ W := Nat.pow_pos (by omega)
      constructor
      · rintro (hwne | hmodne)
        · omega
        · intro heq
          have : 2 ^ W * (evalLimbs (2 ^ W) ws % 2 ^ (idx - W)) = 0 := by omega
          rcases Nat.mul_eq_zero.mp this with hBz | hmz
          · omega
          · exact hmodne hmz
      · intro hne
        by_cases hw0 : w = 0
        · right
          intro hm0
          rw [hw0, hm0, Nat.mul_zero, Nat.add_zero] at hne
          exact hne rfl
        · left; exact hw0

/-- Exact total recursive model of `extract_bits` (`exact_sum.rs:530-544`):
extracts `width` bits (`width ≤ W`) starting at bit index `lsb` from radix-`2^W` limbs.
Matches Rust's `extract_bits` on in-bounds calls `lsb < W * limbs.length` and `1 ≤ width ≤ W`
(`lsb < 4352` and `1 ≤ width ≤ 64` for `[u64; 68]`; Rust panics on `limbs[lsb / 64]` when `lsb ≥ 4352`). -/
def extractBitsLimbs (W : Nat) : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | w :: ws, lsb, width =>
    if lsb < W then
      let low := w / 2 ^ lsb
      let high := match ws with | [] => 0 | wNext :: _ => wNext
      let combined := if lsb == 0 then low else low + high * 2 ^ (W - lsb)
      combined % 2 ^ width
    else
      extractBitsLimbs W ws (lsb - W) width

/-- Exact total arithmetic theorem for `extractBitsLimbs` (matching Rust `extract_bits` at
`exact_sum.rs:530-544` whenever `lsb < W * limbs.length` and `1 ≤ width ≤ W`, i.e.,
`lsb < 4352` and `1 ≤ width ≤ 64` for 68 limbs):
for `width ≤ W` and valid radix-`2^W` limbs,
`extractBitsLimbs W limbs lsb width = (evalLimbs (2^W) limbs / 2^lsb) % 2^width`. -/
theorem extractBits_exact {W : Nat} (hW : 1 ≤ W) :
    ∀ (limbs : List Nat) (lsb width : Nat),
      LimbsValid (2 ^ W) limbs → width ≤ W →
      extractBitsLimbs W limbs lsb width = (evalLimbs (2 ^ W) limbs / 2 ^ lsb) % 2 ^ width
  | [], lsb, width, _, _ => by
    simp [extractBitsLimbs, evalLimbs]
  | w :: ws, lsb, width, hv, hwid => by
    have hw : w < 2 ^ W := hv w (by simp)
    have hvs : LimbsValid (2 ^ W) ws := fun x hx => hv x (List.mem_cons_of_mem w hx)
    simp only [extractBitsLimbs, evalLimbs]
    by_cases hlt : lsb < W
    · simp only [hlt, ↓reduceIte]
      have hpowW : 2 ^ W = 2 ^ lsb * 2 ^ (W - lsb) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hdiv_all : (w + 2 ^ W * evalLimbs (2 ^ W) ws) / 2 ^ lsb =
          w / 2 ^ lsb + 2 ^ (W - lsb) * evalLimbs (2 ^ W) ws := by
        rw [hpowW, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega))]
      rw [hdiv_all]
      by_cases h0 : lsb = 0
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte, Nat.pow_zero, Nat.div_one, Nat.sub_zero]
        have hdvd : 2 ^ width ∣ 2 ^ W := Nat.pow_dvd_pow 2 hwid
        rcases hdvd with ⟨k, hk⟩
        rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      · have hne : (lsb == 0) = false := by simp [h0]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        cases ws with
        | nil => simp [evalLimbs]
        | cons wNext rest =>
          simp only [evalLimbs, Nat.mul_add]
          have hpow1 : ∀ t : Nat, 2 ^ (W - lsb) * (2 ^ W * t) =
              2 ^ width * (2 ^ (W - width) * (2 ^ (W - lsb) * t)) := by
            intro t
            have hdvd : 2 ^ W = 2 ^ width * 2 ^ (W - width) := by
              rw [← Nat.pow_add]; congr 1; omega
            calc
              2 ^ (W - lsb) * (2 ^ W * t)
                  = 2 ^ (W - lsb) * (2 ^ width * 2 ^ (W - width) * t) := by rw [hdvd]
              _ = 2 ^ (W - lsb) * (2 ^ width * (2 ^ (W - width) * t)) := by
                    rw [Nat.mul_assoc (2 ^ width)]
              _ = 2 ^ width * (2 ^ (W - lsb) * (2 ^ (W - width) * t)) := by
                    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (W - lsb)), Nat.mul_assoc]
              _ = 2 ^ width * (2 ^ (W - width) * (2 ^ (W - lsb) * t)) := by
                    congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (W - lsb)), Nat.mul_assoc]
          rw [Nat.mul_comm wNext (2 ^ (W - lsb)), ← Nat.add_assoc, hpow1, Nat.add_mul_mod_self_left]
    · simp only [hlt, ↓reduceIte, extractBits_exact hW ws (lsb - W) width hvs hwid]
      have hpow : 2 ^ lsb = 2 ^ W * 2 ^ (lsb - W) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hfirst : (w + 2 ^ W * evalLimbs (2 ^ W) ws) / 2 ^ W = evalLimbs (2 ^ W) ws := by
        rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hw, Nat.zero_add]
      rw [hfirst]

/-! ## 7. MSB-to-LSB lexicographic limb comparison (`exact_sum.rs:461-467`) -/

/-- Compare two equal-length little-endian limb lists from MSB to LSB (matching
`for i in (0..LIMBS).rev()` in `impl Ord for ExactSum64`). -/
def cmpLimbsRev : List Nat → List Nat → Ordering
  | [], _ => .eq
  | _, [] => .eq
  | a :: as, b :: bs =>
    match cmpLimbsRev as bs with
    | .eq => compare a b
    | ord => ord

/-- Exact refinement of MSB-to-LSB limb comparison (`exact_sum.rs:461-467`):
for equal-length valid radix-`R` limb lists, `cmpLimbsRev a b = compare (evalLimbs R a) (evalLimbs R b)`. -/
theorem cmpLimbsRev_exact {R : Nat} (hR : 1 ≤ R) :
    ∀ (a b : List Nat),
      a.length = b.length → LimbsValid R a → LimbsValid R b →
      cmpLimbsRev a b = compare (evalLimbs R a) (evalLimbs R b)
  | [], [], _, _, _ => rfl
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | a :: as, b :: bs, hlen, hva, hvb => by
    have hlen' : as.length = bs.length := by simpa using hlen
    have ha : a < R := hva a (by simp)
    have hb : b < R := hvb b (by simp)
    have hvas : LimbsValid R as := fun x hx => hva x (List.mem_cons_of_mem a hx)
    have hvbs : LimbsValid R bs := fun x hx => hvb x (List.mem_cons_of_mem b hx)
    have ih := cmpLimbsRev_exact hR as bs hlen' hvas hvbs
    simp only [cmpLimbsRev, evalLimbs, ih]
    simp only [compare, Ord.compare, compareOfLessAndEq]
    by_cases hlt : evalLimbs R as < evalLimbs R bs
    · have hmul : a + R * evalLimbs R as < b + R * evalLimbs R bs := by
        have h1 : evalLimbs R as + 1 ≤ evalLimbs R bs := hlt
        have h2 := Nat.mul_le_mul_left R h1
        rw [Nat.mul_add, Nat.mul_one] at h2
        omega
      simp only [hlt, hmul, ↓reduceIte]
    · by_cases heq : evalLimbs R as = evalLimbs R bs
      · simp only [heq, Nat.lt_irrefl, ↓reduceIte]
        by_cases hab : a < b
        · have h1 : a + R * evalLimbs R bs < b + R * evalLimbs R bs := by omega
          simp only [hab, h1, ↓reduceIte]
        · by_cases haeq : a = b
          · subst haeq; simp only [hab, Nat.lt_irrefl, ↓reduceIte]
          · have h1 : ¬ (a + R * evalLimbs R bs < b + R * evalLimbs R bs) := by omega
            have h2 : ¬ (a + R * evalLimbs R bs = b + R * evalLimbs R bs) := by omega
            simp only [hab, haeq, h1, h2, ↓reduceIte]
      · have hgt : evalLimbs R bs < evalLimbs R as := by omega
        have hmul : b + R * evalLimbs R bs < a + R * evalLimbs R as := by
          have h1 : evalLimbs R bs + 1 ≤ evalLimbs R as := hgt
          have h2 := Nat.mul_le_mul_left R h1
          rw [Nat.mul_add, Nat.mul_one] at h2
          omega
        have h1 : ¬ (a + R * evalLimbs R as < b + R * evalLimbs R bs) := by omega
        have h2 : ¬ (a + R * evalLimbs R as = b + R * evalLimbs R bs) := by omega
        simp only [hlt, heq, h1, h2, ↓reduceIte]

/-! ## 8. Exact `to_f64_bounds` 1-ULP outward bracketing theorem (`exact_sum.rs:289-335`) -/

/-- Order between an exact accumulator magnitude `mag` (in units of `2^-2148`) and a
decoded non-negative extended binary64 value `x` (in subnormal ULPs `2^-1074`, scaled by `S = 2^1074`). -/
def extLtMag (S : Nat) (x : ExtendedF64) (mag : Nat) : Prop :=
  match x with
  | .finite u => u * S < mag
  | .posInf => False

def magLtExt (S : Nat) (mag : Nat) (x : ExtendedF64) : Prop :=
  match x with
  | .finite u => mag < u * S
  | .posInf => True

def extEqMag (S : Nat) (x : ExtendedF64) (mag : Nat) : Prop :=
  match x with
  | .finite u => u * S = mag
  | .posInf => False

/-- Parameterized model of `hce/src/exact_sum.rs:308-334` for subnormal LSB offset `subLsb`
(instantiated to `SUBNORMAL_LSB = 1074` in `encodePosF64Bounds`): returns `(loBits, hiBits, inexact)`
for a positive magnitude `mag` with highest set bit `msb < subLsb + 2098`. -/
def encodePosF64BoundsAt (subLsb mag msb : Nat) : Nat × Nat × Bool :=
  let (truncBits, inexact) :=
    if msb ≥ subLsb + 52 then
      let lsb := msb - 52
      let sig := (mag / 2 ^ lsb) % 2 ^ 53
      let inexact := decide (mag % 2 ^ lsb ≠ 0)
      let expField := msb - (subLsb + 51)
      let frac := sig % 2 ^ 52
      (expField * 2 ^ 52 + frac, inexact)
    else
      let sig := (mag / 2 ^ subLsb) % 2 ^ 52
      let inexact := decide (mag % 2 ^ subLsb ≠ 0)
      (sig, inexact)
  if inexact then (truncBits, truncBits + 1, true)
  else (truncBits, truncBits, false)

/-- Direct model of `hce/src/exact_sum.rs:308-334` (`SUBNORMAL_LSB = 1074`, normal cutoff
`msb ≥ 1126`, finite cutoff `msb < 3172`). -/
def encodePosF64Bounds (mag msb : Nat) : Nat × Nat × Bool :=
  encodePosF64BoundsAt SUBNORMAL_LSB mag msb

/-- Generic derived end-to-end 1-ULP outward bracketing theorem for any subnormal scale
`S = 2 ^ subLsb`, deriving both binary64 endpoints from `encodePosF64BoundsAt` and covering
subnormal, normal, exponent-bin carry, and `f64::MAX -> +inf` via `decodeF64Ext`. -/
theorem to_f64_bounds_derived_bracket_at (subLsb mag msb : Nat)
    (hlo_msb : 2 ^ msb ≤ mag) (hhi_msb : mag < 2 ^ (msb + 1)) (hfin : msb < subLsb + 2098) :
    let S := 2 ^ subLsb
    let (loBits, hiBits, inexact) := encodePosF64BoundsAt subLsb mag msb
    (inexact = false →
      loBits = hiBits ∧ extEqMag S (decodeF64Ext loBits) mag) ∧
    (inexact = true →
      hiBits = loBits + 1 ∧
      extLtMag S (decodeF64Ext loBits) mag ∧
      magLtExt S mag (decodeF64Ext hiBits)) := by
  intro S
  unfold encodePosF64BoundsAt
  have hBpos : 0 < 2 ^ 52 := Nat.pow_pos (by omega)
  have hSpos : 0 < S := Nat.pow_pos (by omega)
  by_cases hnorm : msb ≥ subLsb + 52
  · simp only [hnorm, ↓reduceIte]
    let e := msb - (subLsb + 52)
    let lsb := msb - 52
    have he_lt : e < 2046 := by omega
    have hexp_eq : msb - (subLsb + 51) = e + 1 := by omega
    have hlsb_eq : lsb = e + subLsb := by unfold lsb e; omega
    have hmsb_eq : msb = lsb + 52 := by unfold lsb; omega
    have hstepPos : 0 < 2 ^ lsb := Nat.pow_pos (by omega)
    have hq_ge : 2 ^ 52 ≤ mag / 2 ^ lsb := by
      rw [Nat.le_div_iff_mul_le hstepPos]
      have hpow : 2 ^ 52 * 2 ^ lsb = 2 ^ msb := by
        rw [← Nat.pow_add, Nat.add_comm 52 lsb, ← hmsb_eq]
      rw [hpow]; exact hlo_msb
    have hq_lt : mag / 2 ^ lsb < 2 ^ 53 := by
      rw [Nat.div_lt_iff_lt_mul hstepPos]
      have h53 : 53 + lsb = msb + 1 := by
        rw [hmsb_eq, Nat.add_comm lsb 52, show 53 = 52 + 1 from rfl, Nat.add_right_comm]
      have hpow : 2 ^ 53 * 2 ^ lsb = 2 ^ (msb + 1) := by
        rw [← Nat.pow_add, h53]
      rw [hpow]; exact hhi_msb
    have hsig_eq : (mag / 2 ^ lsb) % 2 ^ 53 = mag / 2 ^ lsb := Nat.mod_eq_of_lt hq_lt
    have hpow53 : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by rw [Nat.pow_succ, Nat.mul_two]
    have hsub_lt : mag / 2 ^ lsb - 2 ^ 52 < 2 ^ 52 :=
      Nat.sub_lt_left_of_lt_add hq_ge (hpow53 ▸ hq_lt)
    have hfrac_eq : (mag / 2 ^ lsb) % 2 ^ 52 = mag / 2 ^ lsb - 2 ^ 52 := by
      have hdecomp : mag / 2 ^ lsb = 2 ^ 52 * 1 + (mag / 2 ^ lsb - 2 ^ 52) := by
        rw [Nat.mul_one, Nat.add_sub_of_le hq_ge]
      conv => lhs; rw [hdecomp]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsub_lt]
    let truncBits := (msb - (subLsb + 51)) * 2 ^ 52 + ((mag / 2 ^ lsb) % 2 ^ 53) % 2 ^ 52
    have htb_eq : truncBits = (e + 1) * 2 ^ 52 + (mag / 2 ^ lsb - 2 ^ 52) := by
      unfold truncBits; rw [hexp_eq, hsig_eq, hfrac_eq]
    have he2_le : e + 2 ≤ 2047 := Nat.add_le_add_right (Nat.succ_le_of_lt he_lt) 1
    have htb_lt : truncBits < 2047 * 2 ^ 52 := by
      rw [htb_eq]
      have h1 : (e + 1) * 2 ^ 52 + (mag / 2 ^ lsb - 2 ^ 52) < (e + 1) * 2 ^ 52 + 2 ^ 52 :=
        Nat.add_lt_add_left hsub_lt _
      have h2 : (e + 1) * 2 ^ 52 + 2 ^ 52 = (e + 2) * 2 ^ 52 := by
        rw [show e + 2 = (e + 1) + 1 from rfl, Nat.add_mul (e + 1) 1 (2 ^ 52), Nat.one_mul]
      have h3 : (e + 2) * 2 ^ 52 ≤ 2047 * 2 ^ 52 := Nat.mul_le_mul_right _ he2_le
      rw [h2] at h1
      exact Nat.lt_of_lt_of_le h1 h3
    have htb_div : truncBits / 2 ^ 52 = e + 1 := by
      rw [htb_eq, Nat.mul_comm (e + 1) (2 ^ 52), Nat.mul_add_div hBpos,
        Nat.div_eq_of_lt hsub_lt, Nat.add_zero]
    have htb_mod : truncBits % 2 ^ 52 = mag / 2 ^ lsb - 2 ^ 52 := by
      rw [htb_eq, Nat.mul_comm (e + 1) (2 ^ 52), Nat.mul_add_mod, Nat.mod_eq_of_lt hsub_lt]
    have hdec_lo : decodeF64Ext truncBits = .finite ((mag / 2 ^ lsb) * 2 ^ e) := by
      have h := decodeF64Ext_of_normal htb_lt htb_div htb_mod
      rw [Nat.add_sub_of_le hq_ge] at h
      exact h
    have hscale_lo : ((mag / 2 ^ lsb) * 2 ^ e) * S = (mag / 2 ^ lsb) * 2 ^ lsb := by
      rw [Nat.mul_assoc, show 2 ^ e * S = 2 ^ lsb by unfold S; rw [← Nat.pow_add, ← hlsb_eq]]
    have hdiv_mag : (mag / 2 ^ lsb) * 2 ^ lsb + mag % 2 ^ lsb = mag := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod mag (2 ^ lsb)
    have hrem_lt : mag % 2 ^ lsb < 2 ^ lsb := Nat.mod_lt mag hstepPos
    change (let p := if decide (mag % 2 ^ lsb ≠ 0) = true then (truncBits, truncBits + 1, true)
        else (truncBits, truncBits, false);
      (p.2.2 = false → p.1 = p.2.1 ∧ extEqMag S (decodeF64Ext p.1) mag) ∧
      (p.2.2 = true → p.2.1 = p.1 + 1 ∧ extLtMag S (decodeF64Ext p.1) mag ∧
        magLtExt S mag (decodeF64Ext p.2.1)))
    by_cases hinex : mag % 2 ^ lsb = 0
    · have hdec_false : decide (mag % 2 ^ lsb ≠ 0) = false := by simp [hinex]
      simp only [hdec_false, Bool.false_eq_true, ↓reduceIte, true_implies, false_implies,
        and_true, true_and]
      rw [hdec_lo]
      simp only [extEqMag]
      rw [hscale_lo]
      conv => rhs; rw [← hdiv_mag]
      rw [hinex, Nat.add_zero]
    · have hdec_true : decide (mag % 2 ^ lsb ≠ 0) = true := by simp [hinex]
      simp only [hdec_true, ↓reduceIte, Bool.true_eq_false, false_implies, true_implies,
        true_and]
      constructor
      · rw [hdec_lo]
        simp only [extLtMag]
        rw [hscale_lo]
        conv => rhs; rw [← hdiv_mag]
        exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hinex)
      · by_cases htop : truncBits + 1 < 2047 * 2 ^ 52
        · by_cases hcarry : (mag / 2 ^ lsb - 2 ^ 52) + 1 < 2 ^ 52
          · have htb1_eq : truncBits + 1 = (e + 1) * 2 ^ 52 + ((mag / 2 ^ lsb - 2 ^ 52) + 1) := by
              rw [htb_eq, Nat.add_assoc]
            have hdiv1 : (truncBits + 1) / 2 ^ 52 = e + 1 := by
              rw [htb1_eq, Nat.mul_comm (e + 1) (2 ^ 52), Nat.mul_add_div hBpos,
                Nat.div_eq_of_lt hcarry, Nat.add_zero]
            have hmod1 : (truncBits + 1) % 2 ^ 52 = (mag / 2 ^ lsb - 2 ^ 52) + 1 := by
              rw [htb1_eq, Nat.mul_comm (e + 1) (2 ^ 52), Nat.mul_add_mod,
                Nat.mod_eq_of_lt hcarry]
            have hdec_hi : decodeF64Ext (truncBits + 1) = .finite ((mag / 2 ^ lsb + 1) * 2 ^ e) := by
              have h := decodeF64Ext_of_normal htop hdiv1 hmod1
              have hadd : 2 ^ 52 + ((mag / 2 ^ lsb - 2 ^ 52) + 1) = mag / 2 ^ lsb + 1 := by
                rw [← Nat.add_assoc, Nat.add_sub_of_le hq_ge]
              rw [hadd] at h
              exact h
            rw [hdec_hi]
            simp only [magLtExt]
            have hscale_hi : ((mag / 2 ^ lsb + 1) * 2 ^ e) * S = (mag / 2 ^ lsb) * 2 ^ lsb + 2 ^ lsb := by
              rw [Nat.mul_assoc, show 2 ^ e * S = 2 ^ lsb by unfold S; rw [← Nat.pow_add, ← hlsb_eq],
                Nat.add_mul, Nat.one_mul]
            rw [hscale_hi]
            conv => lhs; rw [← hdiv_mag]
            exact Nat.add_lt_add_left hrem_lt _
          · have hsub_max : mag / 2 ^ lsb - 2 ^ 52 + 1 = 2 ^ 52 :=
              Nat.le_antisymm hsub_lt (Nat.le_of_not_lt hcarry)
            have hq_succ : mag / 2 ^ lsb + 1 = 2 ^ 53 := by
              calc
                mag / 2 ^ lsb + 1
                    = (2 ^ 52 + (mag / 2 ^ lsb - 2 ^ 52)) + 1 := by rw [Nat.add_sub_of_le hq_ge]
                _ = 2 ^ 52 + (mag / 2 ^ lsb - 2 ^ 52 + 1) := Nat.add_assoc _ _ _
                _ = 2 ^ 52 + 2 ^ 52 := by rw [hsub_max]
                _ = 2 ^ 53 := hpow53.symm
            have htb1_eq : truncBits + 1 = (e + 2) * 2 ^ 52 := by
              rw [htb_eq, Nat.add_assoc, hsub_max,
                show e + 2 = (e + 1) + 1 from rfl, Nat.add_mul (e + 1) 1 (2 ^ 52), Nat.one_mul]
            have hdiv1 : (truncBits + 1) / 2 ^ 52 = (e + 1) + 1 := by
              rw [htb1_eq, Nat.mul_div_left _ hBpos]
            have hmod1 : (truncBits + 1) % 2 ^ 52 = 0 := by
              rw [htb1_eq, Nat.mul_mod_left]
            have hdec_hi : decodeF64Ext (truncBits + 1) = .finite ((mag / 2 ^ lsb + 1) * 2 ^ e) := by
              have h := decodeF64Ext_of_normal htop hdiv1 hmod1
              have hmul_eq : (2 ^ 52 + 0) * 2 ^ (e + 1) = (mag / 2 ^ lsb + 1) * 2 ^ e := by
                rw [Nat.add_zero, hq_succ, Nat.pow_succ 2 52, Nat.pow_succ 2 e,
                  Nat.mul_assoc, Nat.mul_comm 2 (2 ^ e)]
              rw [hmul_eq] at h
              exact h
            rw [hdec_hi]
            simp only [magLtExt]
            have hscale_hi : ((mag / 2 ^ lsb + 1) * 2 ^ e) * S = (mag / 2 ^ lsb) * 2 ^ lsb + 2 ^ lsb := by
              rw [Nat.mul_assoc, show 2 ^ e * S = 2 ^ lsb by unfold S; rw [← Nat.pow_add, ← hlsb_eq],
                Nat.add_mul, Nat.one_mul]
            rw [hscale_hi]
            conv => lhs; rw [← hdiv_mag]
            exact Nat.add_lt_add_left hrem_lt _
        · -- `truncBits = 2047 * 2^52 - 1` (`f64::MAX`), so `truncBits + 1` decodes to `.posInf`!
          unfold decodeF64Ext
          rw [if_neg htop]
          trivial
  · -- Subnormal branch: `msb < subLsb + 52`, so `mag < 2^(subLsb + 52) = 2^52 * S`.
    simp only [hnorm, ↓reduceIte]
    have hmsb_le : msb + 1 ≤ subLsb + 52 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnorm)
    have hq_lt : mag / S < 2 ^ 52 := by
      rw [Nat.div_lt_iff_lt_mul hSpos]
      have hpow : 2 ^ 52 * S = 2 ^ (subLsb + 52) := by
        unfold S; rw [← Nat.pow_add, Nat.add_comm]
      have hle : 2 ^ (msb + 1) ≤ 2 ^ (subLsb + 52) := Nat.pow_le_pow_right (by decide) hmsb_le
      rw [hpow]
      exact Nat.lt_of_lt_of_le hhi_msb hle
    have hsig_eq : (mag / S) % 2 ^ 52 = mag / S := Nat.mod_eq_of_lt hq_lt
    have hB_lt_inf : 2 ^ 52 < 2047 * 2 ^ 52 := by
      have h := Nat.mul_lt_mul_of_pos_right (n := 1) (m := 2047) (by decide) hBpos
      rw [Nat.one_mul] at h
      exact h
    have htb_lt : mag / S < 2047 * 2 ^ 52 := Nat.lt_trans hq_lt hB_lt_inf
    have hdec_lo : decodeF64Ext (mag / S) = .finite (mag / S) := by
      unfold decodeF64Ext decodeF64Unit decodeFloatUnit
      simp only [htb_lt, ↓reduceIte, Nat.div_eq_of_lt hq_lt, beq_self_eq_true,
        Nat.mod_eq_of_lt hq_lt]
    have hdiv_mag : (mag / S) * S + mag % S = mag := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod mag S
    have hrem_lt : mag % S < S := Nat.mod_lt mag hSpos
    change (let truncBits := (mag / S) % 2 ^ 52;
      let inexact := decide (mag % S ≠ 0);
      let p := if inexact = true then (truncBits, truncBits + 1, true) else (truncBits, truncBits, false);
      (p.2.2 = false → p.1 = p.2.1 ∧ extEqMag S (decodeF64Ext p.1) mag) ∧
      (p.2.2 = true → p.2.1 = p.1 + 1 ∧ extLtMag S (decodeF64Ext p.1) mag ∧ magLtExt S mag (decodeF64Ext p.2.1)))
    rw [hsig_eq]
    by_cases hinex : mag % S = 0
    · have hdec_false : decide (mag % S ≠ 0) = false := by simp [hinex]
      simp only [hdec_false, Bool.false_eq_true, ↓reduceIte, true_implies, false_implies,
        and_true, true_and]
      rw [hdec_lo]
      simp only [extEqMag]
      conv => rhs; rw [← hdiv_mag]
      rw [hinex, Nat.add_zero]
    · have hdec_true : decide (mag % S ≠ 0) = true := by simp [hinex]
      simp only [hdec_true, ↓reduceIte, Bool.true_eq_false, false_implies, true_implies,
        true_and]
      constructor
      · rw [hdec_lo]
        simp only [extLtMag]
        conv => rhs; rw [← hdiv_mag]
        exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hinex)
      · have hhi_fin : mag / S + 1 < 2047 * 2 ^ 52 := Nat.lt_of_le_of_lt hq_lt hB_lt_inf
        have hdec_hi : decodeF64Ext (mag / S + 1) = .finite (mag / S + 1) := by
          by_cases hsub1 : mag / S + 1 < 2 ^ 52
          · unfold decodeF64Ext decodeF64Unit decodeFloatUnit
            simp only [hhi_fin, ↓reduceIte, Nat.div_eq_of_lt hsub1, beq_self_eq_true,
              Nat.mod_eq_of_lt hsub1]
          · have hminPos : mag / S + 1 = 2 ^ 52 :=
              Nat.le_antisymm hq_lt (Nat.le_of_not_lt hsub1)
            rw [hminPos]
            have hdiv1 : 2 ^ 52 / 2 ^ 52 = 0 + 1 := Nat.div_self hBpos
            have hmod1 : 2 ^ 52 % 2 ^ 52 = 0 := Nat.mod_self (2 ^ 52)
            have h := decodeF64Ext_of_normal hB_lt_inf hdiv1 hmod1
            simpa using h
        rw [hdec_hi]
        simp only [magLtExt]
        rw [Nat.add_mul, Nat.one_mul]
        conv => lhs; rw [← hdiv_mag]
        exact Nat.add_lt_add_left hrem_lt _

/-- Limb-based model of `hce/src/exact_sum.rs:308-334` calling `extractBitsLimbs` and
`anyBitBelowLimbs` directly over radix-`2^64` limbs. -/
def encodePosF64BoundsLimbs (limbs : List Nat) (msb : Nat) : Nat × Nat × Bool :=
  let (truncBits, inexact) :=
    if msb ≥ SUBNORMAL_LSB + 52 then
      let lsb := msb - 52
      let sig := extractBitsLimbs 64 limbs lsb 53
      let inexact := anyBitBelowLimbs 64 limbs lsb
      let expField := msb - (SUBNORMAL_LSB + 51)
      let frac := sig % 2 ^ 52
      (expField * 2 ^ 52 + frac, inexact)
    else
      let sig := extractBitsLimbs 64 limbs SUBNORMAL_LSB 52
      let inexact := anyBitBelowLimbs 64 limbs SUBNORMAL_LSB
      (sig, inexact)
  if inexact then (truncBits, truncBits + 1, true)
  else (truncBits, truncBits, false)

/-- Limb-to-integer refinement bridge: `encodePosF64BoundsLimbs` equals `encodePosF64Bounds`
evaluated at `evalLimbs (2^64) limbs`, closing the end-to-end chain from radix-`2^64` limb
extraction (`extractBitsLimbs`, `anyBitBelowLimbs`) to `decodeF64Ext` bracketing. -/
theorem encodePosF64BoundsLimbs_eq (limbs : List Nat) (msb : Nat)
    (hv : LimbsValid (2 ^ 64) limbs) :
    encodePosF64BoundsLimbs limbs msb = encodePosF64Bounds (evalLimbs (2 ^ 64) limbs) msb := by
  unfold encodePosF64BoundsLimbs encodePosF64Bounds encodePosF64BoundsAt
  by_cases hnorm : msb ≥ SUBNORMAL_LSB + 52
  · simp only [hnorm, ↓reduceIte]
    have hsig := extractBits_exact (W := 64) (by decide) limbs (msb - 52) 53 hv (by decide)
    have hinex : anyBitBelowLimbs 64 limbs (msb - 52) =
        decide (evalLimbs (2 ^ 64) limbs % 2 ^ (msb - 52) ≠ 0) := by
      cases h : anyBitBelowLimbs 64 limbs (msb - 52)
      · symm
        rw [decide_eq_false_iff_not]
        intro hne
        have := (anyBitBelow_iff_mod_ne_zero (W := 64) (by decide) limbs (msb - 52) hv).mpr hne
        rw [h] at this
        exact Bool.noConfusion this
      · symm
        rw [decide_eq_true_eq]
        exact (anyBitBelow_iff_mod_ne_zero (W := 64) (by decide) limbs (msb - 52) hv).mp h
    rw [hsig, hinex]
  · simp only [hnorm, ↓reduceIte]
    have hsig := extractBits_exact (W := 64) (by decide) limbs SUBNORMAL_LSB 52 hv (by decide)
    have hinex : anyBitBelowLimbs 64 limbs SUBNORMAL_LSB =
        decide (evalLimbs (2 ^ 64) limbs % 2 ^ SUBNORMAL_LSB ≠ 0) := by
      cases h : anyBitBelowLimbs 64 limbs SUBNORMAL_LSB
      · symm
        rw [decide_eq_false_iff_not]
        intro hne
        have := (anyBitBelow_iff_mod_ne_zero (W := 64) (by decide) limbs SUBNORMAL_LSB hv).mpr hne
        rw [h] at this
        exact Bool.noConfusion this
      · symm
        rw [decide_eq_true_eq]
        exact (anyBitBelow_iff_mod_ne_zero (W := 64) (by decide) limbs SUBNORMAL_LSB hv).mp h
    rw [hsig, hinex]

/-- Derived end-to-end 1-ULP outward bracketing theorem for `encodePosF64Bounds` (and, via
`encodePosF64BoundsLimbs_eq`, the limb-based encoder `encodePosF64BoundsLimbs` matching
`hce/src/exact_sum.rs:308-334` without assuming any decoded endpoint equations):
for ANY positive magnitude `mag` with highest set bit `msb < 3172` (`2^msb ≤ mag < 2^(msb + 1)`),
scaling decoded binary64 subnormal ULPs by `S = 2^SUBNORMAL_LSB = 2^1074`:
- when `inexact = false`, `loBits = hiBits` and `decodeF64Ext loBits` equals `mag` exactly;
- when `inexact = true`, `hiBits = loBits + 1` (adjacent binary64 bit patterns, including
  `max_subnormal -> MIN_POSITIVE`, and `(f64::MAX, +inf)` for every magnitude strictly above
  `f64::MAX` starting at `f64::MAX + 2^-2148`, e.g., `f64::MAX + 2^969`) and
  `decodeF64Ext loBits < mag < decodeF64Ext hiBits`! -/
theorem to_f64_bounds_derived_bracket (mag msb : Nat)
    (hlo_msb : 2 ^ msb ≤ mag) (hhi_msb : mag < 2 ^ (msb + 1)) (hfin : msb < 3172) :
    let S := 2 ^ SUBNORMAL_LSB
    let (loBits, hiBits, inexact) := encodePosF64Bounds mag msb
    (inexact = false →
      loBits = hiBits ∧ extEqMag S (decodeF64Ext loBits) mag) ∧
    (inexact = true →
      hiBits = loBits + 1 ∧
      extLtMag S (decodeF64Ext loBits) mag ∧
      magLtExt S mag (decodeF64Ext hiBits)) :=
  to_f64_bounds_derived_bracket_at SUBNORMAL_LSB mag msb hlo_msb hhi_msb hfin

/-- Conditional finite-endpoint helper lemma for outward bracketing: given finite decoded
endpoint equations `hlo` and `hhi`, establishes exact equality when `mag % 2^lsb = 0`,
strict finite bracketing when `mag % 2^lsb ≠ 0`, and that `roundShiftNE` picks one of the
two endpoints. (For the derived positive-magnitude binary64 proof on `msb < 3172` covering
subnormal, normal, and the `f64::MAX -> +inf` boundary at `exact_sum.rs:308-334`, see
`to_f64_bounds_derived_bracket`.) -/
theorem to_f64_bounds_tight_bracket {B S lsb mag truncBits : Nat} (hsh : 1 ≤ lsb)
    (hlo : decodeFloatUnit B truncBits * S = (mag / 2 ^ lsb) * 2 ^ lsb)
    (hhi : decodeFloatUnit B (truncBits + 1) * S = (mag / 2 ^ lsb + 1) * 2 ^ lsb) :
    (mag % 2 ^ lsb = 0 →
      decodeFloatUnit B truncBits * S = mag) ∧
    (mag % 2 ^ lsb ≠ 0 →
      decodeFloatUnit B truncBits * S < mag ∧
      mag < decodeFloatUnit B (truncBits + 1) * S) ∧
    (roundShiftNE mag lsb = mag / 2 ^ lsb ∨ roundShiftNE mag lsb = mag / 2 ^ lsb + 1) := by
  have hstepPos : 0 < 2 ^ lsb := Nat.pow_pos (by omega)
  have hdiv : 2 ^ lsb * (mag / 2 ^ lsb) + mag % 2 ^ lsb = mag := Nat.div_add_mod mag (2 ^ lsb)
  have hrem : mag % 2 ^ lsb < 2 ^ lsb := Nat.mod_lt mag hstepPos
  have hmul_comm : (mag / 2 ^ lsb) * 2 ^ lsb = 2 ^ lsb * (mag / 2 ^ lsb) := Nat.mul_comm _ _
  have hhi_exp : (mag / 2 ^ lsb + 1) * 2 ^ lsb = 2 ^ lsb * (mag / 2 ^ lsb) + 2 ^ lsb := by
    rw [Nat.add_mul, Nat.one_mul, hmul_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro h0; omega
  · intro hne; omega
  · unfold roundShiftNE
    have hne0 : (lsb == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    split
    · right; rfl
    · left; rfl

end ExactSum.Limbs

#print axioms ExactSum.Limbs.evalLimbs_lt_pow
#print axioms ExactSum.Limbs.limbAdd_exact
#print axioms ExactSum.Limbs.limbAdd_mod_eq
#print axioms ExactSum.Limbs.limbSub_exact
#print axioms ExactSum.Limbs.limbNeg_exact
#print axioms ExactSum.Limbs.limbNeg_mod_eq
#print axioms ExactSum.Limbs.splitShiftedDouble_exact
#print axioms ExactSum.Limbs.evalLimbs_placed_double
#print axioms ExactSum.Limbs.anyBitBelow_iff_mod_ne_zero
#print axioms ExactSum.Limbs.extractBits_exact
#print axioms ExactSum.Limbs.cmpLimbsRev_exact
#print axioms ExactSum.Limbs.encodePosF64BoundsLimbs_eq
#print axioms ExactSum.Limbs.to_f64_bounds_derived_bracket
#print axioms ExactSum.Limbs.to_f64_bounds_tight_bracket
