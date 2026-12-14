/-!
# checked integer cost circuits: safe ceiling, GCD-cancelled binomials, and H3/H4 refutations

Mechanizes the checked-width arithmetic kernel (discharging `_Arithmetic_Blueprint.lean`)
on core Lean 4.31.0 (no Mathlib, zero `sorry`):

1. Safe ceiling `ceilDiv a d = (a / d) + [a % d ≠ 0]`: soundness, leastness, width fit (`≤ a`),
   plus `(U64_MAX + 2 - 1)` overflow witness.
2. Ascending pre-multiply GCD-cancelled binomial kernel `binomW B n k`:
   PROVED exact soundness AND width-completeness (`binomW B n k = some r ↔ binomSpec n k ≤ B ∧ r = binomSpec n k`).
3. Counterexamples to naive binomial compilers:
   - descending `C(132, 132)` overflows `u128` at middle `C(132, 66)`;
   - raw ascending multiply overflows `u128` at `n = 2^43 + 2, k = 3` (`3 * C(n, 3) > U128_MAX`);
   - zero-factor product `C(U64_MAX, 10) * C(0, 1) = 0` needs zero check BEFORE multiply.
4. H3 per-term vs global-`u128`: `x/2 + y/2` at `x = y = U64_MAX` causes spurious refusal
   under per-term `u128` ceiling (`U64_MAX + 1`), while global-`u128` is exact; plus general
   `< t` additive overapproximation bound.
5. H4 dyadic rounding refutations: `c = 1/65536, s = 8` produces 256x relative error;
   `c = 4/3, s = 1, n = 3 * 2^62 - 1` causes spurious `u64` overflow refusal.
-/

namespace CostCircuits.Arithmetic

def U64_MAX : Nat := 2 ^ 64 - 1
def U128_MAX : Nat := 2 ^ 128 - 1

/-! ## 1. Safe integer ceiling `ceilDiv` -/

/-- Overflow-safe integer ceiling `(a / d) + [a % d ≠ 0]`. -/
def ceilDiv (a d : Nat) : Nat :=
  a / d + if a % d == 0 then 0 else 1

theorem ceilDiv_sound {a d : Nat} (hd : 0 < d) : a ≤ ceilDiv a d * d := by
  unfold ceilDiv
  have hdiv := Nat.div_add_mod a d
  have hmod := Nat.mod_lt a hd
  by_cases hm : a % d = 0
  · simp only [hm, beq_self_eq_true, ↓reduceIte, Nat.add_zero]
    rw [Nat.mul_comm]
    omega
  · simp only [beq_iff_eq, hm, ↓reduceIte]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega

theorem ceilDiv_least {a d q : Nat} (hd : 0 < d) (h : a ≤ q * d) : ceilDiv a d ≤ q := by
  unfold ceilDiv
  have hdiv := Nat.div_add_mod a d
  have hmod := Nat.mod_lt a hd
  by_cases hm : a % d = 0
  · simp only [hm, beq_self_eq_true, ↓reduceIte, Nat.add_zero]
    have : d * (a / d) ≤ d * q := by rw [Nat.mul_comm d q]; omega
    exact Nat.le_of_mul_le_mul_left this hd
  · simp only [beq_iff_eq, hm, ↓reduceIte]
    have hlt : d * (a / d) < d * q := by rw [Nat.mul_comm d q]; omega
    have hlt' : a / d < q := Nat.lt_of_mul_lt_mul_left hlt
    omega

/-- `ceilDiv a d` never exceeds `a` when `d ≥ 1`, so it fits in `a`'s bit-width without
any addition overflow. -/
theorem ceilDiv_le_input {a d : Nat} (hd : 1 ≤ d) : ceilDiv a d ≤ a := by
  apply ceilDiv_least (by omega)
  calc
    a = a * 1 := (Nat.mul_one a).symm
    _ ≤ a * d := Nat.mul_le_mul_left a hd

/-- Naive `(a + d - 1) / d` overflows `u64` at `a = U64_MAX, d = 2`, whereas `ceilDiv` fits. -/
theorem naive_ceil_overflows_u64 :
    U64_MAX + 2 - 1 > U64_MAX ∧
    ceilDiv U64_MAX 2 = 2 ^ 63 ∧
    ceilDiv U64_MAX 2 ≤ U64_MAX := by
  decide

/-! ## 2. Ascending GCD-cancelled checked binomial kernel (`binomW`) -/

/-- Mathematical binomial coefficient specification. -/
def binomSpec : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomSpec n k + binomSpec n (k + 1)

theorem binomSpec_gt_zero : ∀ n k, n < k → binomSpec n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [binomSpec]
    rw [binomSpec_gt_zero n k (by omega), binomSpec_gt_zero n (k + 1) (by omega)]

theorem binomSpec_self : ∀ n, binomSpec n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [binomSpec, binomSpec_self n, binomSpec_gt_zero n (n + 1) (Nat.lt_succ_self n)]

theorem binomSpec_symm : ∀ n k, k ≤ n → binomSpec n k = binomSpec n (n - k)
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by omega
  | n + 1, 0, _ => by simp [binomSpec, binomSpec_self]
  | n + 1, k + 1, h => by
    by_cases heq : k = n
    · subst heq
      simp [binomSpec, binomSpec_self, binomSpec_gt_zero k (k + 1) (Nat.lt_succ_self k)]
    · have hkn : k < n := by omega
      obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
      have h1 : n + 1 - (k + 1) = m + 1 := by omega
      have h2 : n - (k + 1) = m := by omega
      rw [h1]
      simp only [binomSpec]
      have ih1 := binomSpec_symm n k (by omega)
      have ih2 := binomSpec_symm n (k + 1) (by omega)
      rw [hm] at ih1
      rw [h2] at ih2
      rw [ih1, ih2, Nat.add_comm]

/-- Key multiplicative step identity: `i * C(n, i) = (n - i + 1) * C(n, i - 1)` for `1 ≤ i ≤ n`. -/
theorem binomSpec_mul_step : ∀ n i, 1 ≤ i → i ≤ n →
    i * binomSpec n i = (n - i + 1) * binomSpec n (i - 1)
  | 0, _, h1, h2 => by omega
  | n + 1, 0, h1, _ => by omega
  | n + 1, 1, _, _ => by
    have h1c : ∀ m, binomSpec m 1 = m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp [binomSpec, ih, Nat.add_comm]
    simp only [binomSpec, h1c, Nat.sub_self, Nat.one_mul]
    omega
  | n + 1, i + 2, _, hle => by
    by_cases htop : i + 2 = n + 1
    · have hn : n = i + 1 := by omega
      subst hn
      have h1 : binomSpec (i + 2) (i + 2) = 1 := binomSpec_self (i + 2)
      have h2 : binomSpec (i + 2) (i + 1) = i + 2 := by
        rw [binomSpec_symm (i + 2) (i + 1) (by omega)]
        have : i + 2 - (i + 1) = 1 := by omega
        rw [this]
        have h1c : ∀ m, binomSpec m 1 = m := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => simp [binomSpec, ih, Nat.add_comm]
        exact h1c (i + 2)
      have hsub : i + 2 - 1 = i + 1 := rfl
      have hsub0 : i + 1 + 1 - (i + 2) = 0 := by omega
      have hplus : i + 1 + 1 = i + 2 := rfl
      rw [hsub, hsub0, hplus, h1, h2]
      omega
    · have ih1 := binomSpec_mul_step n (i + 1) (by omega) (by omega)
      have ih2 := binomSpec_mul_step n (i + 2) (by omega) (by omega)
      have hsub1 : i + 1 - 1 = i := by omega
      have hsub2 : i + 2 - 1 = i + 1 := by omega
      rw [hsub1] at ih1
      rw [hsub2] at ih2 ⊢
      have hstep_l : (i + 2) * binomSpec (n + 1) (i + 2) =
          (i + 1) * binomSpec n (i + 1) + binomSpec n (i + 1) + (i + 2) * binomSpec n (i + 2) := by
        simp only [binomSpec]
        rw [Nat.mul_add]
        have h12 : (i + 2) * binomSpec n (i + 1) = (i + 1) * binomSpec n (i + 1) + binomSpec n (i + 1) := by
          have : i + 2 = (i + 1) + 1 := rfl
          rw [this, Nat.add_mul, Nat.one_mul]
        rw [h12]
      rw [hstep_l, ih1, ih2]
      have ha : n + 1 - (i + 2) + 1 = n - (i + 1) + 1 := by omega
      have hb : n - (i + 1) + 1 = (n - (i + 2) + 1) + 1 := by omega
      rw [ha]
      simp only [binomSpec]
      rw [Nat.mul_add]
      have hmul : (n - (i + 1) + 1) * binomSpec n (i + 1) =
          (n - (i + 2) + 1) * binomSpec n (i + 1) + binomSpec n (i + 1) := by
        rw [hb, Nat.add_mul, Nat.one_mul]
      omega

/-- Monotonicity of `C(n, i)` on the ascending half `i ≤ n - i` (i.e. `2 * i ≤ n`):
for `1 ≤ i` and `i ≤ k ≤ n / 2`, `C(n, i - 1) ≤ C(n, i)`. -/
theorem binomSpec_mono_half {n i : Nat} (h1 : 1 ≤ i) (hhalf : 2 * i ≤ n) :
    binomSpec n (i - 1) ≤ binomSpec n i := by
  have hstep := binomSpec_mul_step n i h1 (by omega)
  have hcoef : i ≤ n - i + 1 := by omega
  have hle : i * binomSpec n (i - 1) ≤ i * binomSpec n i := by
    rw [hstep]
    exact Nat.mul_le_mul_right _ hcoef
  exact Nat.le_of_mul_le_mul_left hle (by omega)

/-- Ascending monotonicity across the range `0 ≤ i ≤ k ≤ n / 2`. -/
theorem binomSpec_le_of_le_half {n i k : Nat} (hik : i ≤ k) (hk : 2 * k ≤ n) :
    binomSpec n i ≤ binomSpec n k := by
  induction k with
  | zero =>
    have : i = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ k ih =>
    by_cases heq : i = k + 1
    · subst heq; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (binomSpec_mono_half (by omega) hk)

/-- Checked multiplication capped at width bound `B`. -/
def mulChecked (B a b : Nat) : Option Nat :=
  if a * b ≤ B then some (a * b) else none

/-- One ascending GCD-cancelled step from `acc = C(n, i - 1)` to `C(n, i)` with
`a_i = n - i + 1`, dividing BEFORE multiplying so no intermediate value exceeds `max(acc, C(n, i))`. -/
def binomStep (B acc a_i i : Nat) : Option Nat :=
  let g := Nat.gcd a_i i
  let num := a_i / g
  let den := i / g
  let reduced := acc / den
  mulChecked B reduced num

/-- Structurally recursive loop for `binomW` (kernel-reducible under `decide`). -/
def binomLoop (B n : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, acc => some acc
  | rem + 1, i, acc =>
    match binomStep B acc (n - i + 1) i with
    | none => none
    | some next => binomLoop B n rem (i + 1) next

/-- Ascending GCD-cancelled checked binomial loop, exploiting `k' = min k (n - k)`. -/
def binomW (B n k : Nat) : Option Nat :=
  if k > n then some 0
  else binomLoop B n (min k (n - k)) 1 1

/-- Exact divisibility lemma for GCD-cancelled step:
when `i * next = a_i * acc` (`i ≥ 1`), setting `g = gcd a_i i`, `den = i / g`, `num = a_i / g`,
we have `den ∣ acc` and `(acc / den) * num = next`! -/
private theorem gcd_cancel_step_exact {acc a_i i next : Nat} (hi : 1 ≤ i)
    (heq : i * next = a_i * acc) :
    let g := Nat.gcd a_i i
    (acc / (i / g)) * (a_i / g) = next := by
  intro g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a_i (by omega)
  have hga : g ∣ a_i := Nat.gcd_dvd_left a_i i
  have hgi : g ∣ i := Nat.gcd_dvd_right a_i i
  have ha_eq : g * (a_i / g) = a_i := Nat.mul_div_cancel' hga
  have hi_eq : g * (i / g) = i := Nat.mul_div_cancel' hgi
  have hcop : Nat.Coprime (a_i / g) (i / g) := by
    have hcop' : Nat.gcd (a_i / g) (i / g) = 1 := by
      have hmul : g * Nat.gcd (a_i / g) (i / g) = g * 1 := by
        rw [← Nat.gcd_mul_left, ha_eq, hi_eq, Nat.mul_one]
      exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
    exact hcop'
  have hreduced_eq : (i / g) * next = (a_i / g) * acc := by
    have h1 : g * ((i / g) * next) = g * ((a_i / g) * acc) := by
      rw [← Nat.mul_assoc, hi_eq, ← Nat.mul_assoc, ha_eq, heq]
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1
  have hdvd : (i / g) ∣ (a_i / g) * acc := ⟨next, hreduced_eq.symm⟩
  have hdvd_acc : (i / g) ∣ acc := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left hdvd
  have hdiv_pos : 0 < i / g := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, Nat.mul_zero] at hi_eq
    omega
  have hmul_eq : (i / g) * ((acc / (i / g)) * (a_i / g)) = (i / g) * next := by
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' hdvd_acc, Nat.mul_comm acc _, hreduced_eq]
  exact Nat.eq_of_mul_eq_mul_left hdiv_pos hmul_eq

private theorem binomLoop_spec {B n : Nat} :
    ∀ rem i, 1 ≤ i → 2 * (i - 1 + rem) ≤ n → binomSpec n (i - 1) ≤ B →
      (∀ r, binomLoop B n rem i (binomSpec n (i - 1)) = some r →
          r = binomSpec n (i - 1 + rem) ∧ binomSpec n (i - 1 + rem) ≤ B) ∧
      (binomSpec n (i - 1 + rem) ≤ B →
          binomLoop B n rem i (binomSpec n (i - 1)) = some (binomSpec n (i - 1 + rem)))
  | 0, i, _, _, haccB => by
    simp only [binomLoop, Nat.add_zero]
    exact ⟨fun r hr => by injection hr with h; exact ⟨h.symm, haccB⟩, fun _ => trivial⟩
  | rem + 1, i, hi1, hhalf, haccB => by
    have hstep_eq : i * binomSpec n i = (n - i + 1) * binomSpec n (i - 1) :=
      binomSpec_mul_step n i hi1 (by omega)
    have hcancel :
        (binomSpec n (i - 1) / (i / Nat.gcd (n - i + 1) i)) * ((n - i + 1) / Nat.gcd (n - i + 1) i) =
          binomSpec n i :=
      gcd_cancel_step_exact hi1 hstep_eq
    have hidx : i - 1 + (rem + 1) = i + rem := by omega
    simp only [binomLoop, binomStep, mulChecked, hcancel, hidx]
    by_cases hfit : binomSpec n i ≤ B
    · simp only [hfit, ↓reduceIte]
      have hih := binomLoop_spec (B := B) (n := n) rem (i + 1) (by omega) (by omega) (by simpa using hfit)
      simpa using hih
    · simp only [hfit, ↓reduceIte]
      refine ⟨(fun r hr => by cases hr), ?_⟩
      intro hfinal
      have hmono := binomSpec_le_of_le_half (n := n) (i := i) (k := i + rem) (by omega) (by omega)
      omega

/-- THEOREM:
For EVERY width bound `B ≥ 1`, `n`, and `k`, the ascending GCD-cancelled kernel `binomW B n k`
succeeds with `some r` IF AND ONLY IF `binomSpec n k ≤ B` (and `r = binomSpec n k`).
No intermediate value EVER overflows when the final answer fits in `[0, B]`! -/
theorem binomW_sound_and_complete {B : Nat} (hB : 1 ≤ B) (n k : Nat) :
    (∀ r, binomW B n k = some r → r = binomSpec n k ∧ binomSpec n k ≤ B) ∧
    (binomSpec n k ≤ B → binomW B n k = some (binomSpec n k)) := by
  unfold binomW
  by_cases hgt : k > n
  · simp only [hgt, ↓reduceIte]
    have h0 := binomSpec_gt_zero n k hgt
    rw [h0]
    exact ⟨fun r hr => by injection hr with h; subst h; exact ⟨rfl, Nat.zero_le B⟩, fun _ => rfl⟩
  · simp only [hgt, ↓reduceIte]
    have hsym : binomSpec n (min k (n - k)) = binomSpec n k := by
      by_cases hle : k ≤ n - k
      · have : min k (n - k) = k := by omega
        rw [this]
      · have : min k (n - k) = n - k := by omega
        rw [this, ← binomSpec_symm n k (by omega)]
    have h2k : 2 * (1 - 1 + min k (n - k)) ≤ n := by omega
    have hbase : binomSpec n (1 - 1) ≤ B := by simpa [binomSpec] using hB
    have hres := binomLoop_spec (B := B) (n := n) (min k (n - k)) 1 (Nat.le_refl 1) h2k hbase
    simpa [binomSpec, hsym] using hres

/-! ## 3. Exact counterexamples to naive binomial & ceiling compilation -/

/-- Descending `C(132, 132) = 1` fits in `u64`, yet middle `C(132, 66) > U128_MAX`! -/
theorem descending_binom_overflows_u128 :
    binomSpec 132 132 = 1 ∧
    binomW U128_MAX 132 132 = some 1 ∧
    binomSpec 132 66 > U128_MAX := by
  refine ⟨binomSpec_self 132, by decide, ?_⟩
  have hnone : binomW U128_MAX 132 66 = none := by decide
  have hcomp := (binomW_sound_and_complete (B := U128_MAX) (by decide) 132 66).2
  by_cases hle : binomSpec 132 66 ≤ U128_MAX
  · have hsome := hcomp hle
    rw [hnone] at hsome; cases hsome
  · omega

/-- Raw ascending multiplication overflows `u128` at `n = 2^43 + 2, k = 3`:
`C(n, 3) ≤ U128_MAX`, yet the uncancelled product `C(n, 2) * (n - 2) = 3 * C(n, 3) > U128_MAX`!
Our GCD-cancelled `binomW U128_MAX n 3` succeeds cleanly. -/
theorem raw_ascending_binom_overflows_u128 :
    let n : Nat := 2 ^ 43 + 2
    let c2 : Nat := n * (n - 1) / 2
    let c3 : Nat := c2 * (n - 2) / 3
    c3 ≤ U128_MAX ∧
    c2 * (n - 2) > U128_MAX ∧
    binomW U128_MAX n 3 = some c3 := by
  decide

/-- Zero-factor precheck witness: `C(U64_MAX, 10) * C(0, 1) = 0`, yet evaluating the first
factor overflows `u128` unless zero factors (`n < k`) are checked before multiplication! -/
theorem zero_factor_guard_witness :
    binomW U128_MAX U64_MAX 10 = none ∧
    binomW U128_MAX 0 1 = some 0 := by
  decide

/-! ## 4. H3: per-term `u128` ceiling refusal vs global-`u128` completeness + `< t` bound -/

/-- H3 witness: for `p(x, y) = x/2 + y/2` at `x = y = U64_MAX`, exact `ceil(p) = U64_MAX`
fits in `u64` (and global `u128` numerator `x + y = 2 * U64_MAX ≤ U128_MAX` succeeds),
yet per-term ceiling sums `ceil(x/2) + ceil(y/2) = U64_MAX + 1 > U64_MAX`! -/
theorem h3_perterm_refusal_vs_global_u128 :
    let x := U64_MAX
    let y := U64_MAX
    x + y ≤ U128_MAX ∧
    ceilDiv (x + y) 2 = U64_MAX ∧
    ceilDiv (x + y) 2 ≤ U64_MAX ∧
    ceilDiv x 2 + ceilDiv y 2 = U64_MAX + 1 ∧
    ceilDiv x 2 + ceilDiv y 2 > U64_MAX := by
  decide

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- General per-term ceiling overapproximation bound:
for a common denominator `D ≥ 1` and `t = xs.length` terms (`t ≥ 1`),
`ceil(∑ xs / D) ≤ ∑ ceil(x_i / D) < ceil(∑ xs / D) + t`. -/
theorem perterm_ceil_bound {D : Nat} (hD : 0 < D) (xs : List Nat) :
    ceilDiv (sumList xs) D ≤ sumList (xs.map (fun x => ceilDiv x D)) ∧
    (xs ≠ [] → sumList (xs.map (fun x => ceilDiv x D)) < ceilDiv (sumList xs) D + xs.length) := by
  have hlow : ∀ ys : List Nat, ceilDiv (sumList ys) D ≤ sumList (ys.map (fun x => ceilDiv x D)) := by
    intro ys
    apply ceilDiv_least hD
    induction ys with
    | nil => simp [sumList]
    | cons y rest ih =>
      simp only [List.map_cons, sumList, Nat.add_mul]
      exact Nat.add_le_add (ceilDiv_sound hD) ih
  refine ⟨hlow xs, ?_⟩
  intro hne
  -- Show `D * ∑ ceil(x_i / D) ≤ ∑ x_i + t * (D - 1)`, hence `∑ ceil ≤ ceil(∑ / D) + t - 1`!
  have hmul_ub : ∀ ys : List Nat,
      sumList (ys.map (fun x => ceilDiv x D)) * D ≤ sumList ys + ys.length * (D - 1) := by
    intro ys
    induction ys with
    | nil => simp [sumList]
    | cons y rest ih =>
      simp only [List.map_cons, sumList, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hsingle : ceilDiv y D * D ≤ y + (D - 1) := by
        unfold ceilDiv
        have hdiv := Nat.div_add_mod y D
        have hmod := Nat.mod_lt y hD
        by_cases hm : y % D = 0
        · simp only [hm, beq_self_eq_true, ↓reduceIte, Nat.add_zero]
          rw [Nat.mul_comm]; omega
        · simp only [beq_iff_eq, hm, ↓reduceIte, Nat.add_mul, Nat.one_mul]
          rw [Nat.mul_comm]; omega
      omega
  have hub := hmul_ub xs
  have hlen_pos : 1 ≤ xs.length := by
    cases xs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hceil_ge : sumList xs ≤ ceilDiv (sumList xs) D * D := ceilDiv_sound hD
  have hlt_mul : sumList (xs.map (fun x => ceilDiv x D)) * D <
      (ceilDiv (sumList xs) D + xs.length) * D := by
    rw [Nat.add_mul]
    have : xs.length * (D - 1) < xs.length * D := by
      have : xs.length * (D - 1) + xs.length = xs.length * D := by
        have h1 : (D - 1) + 1 = D := by omega
        calc
          xs.length * (D - 1) + xs.length = xs.length * (D - 1) + xs.length * 1 := by rw [Nat.mul_one]
          _ = xs.length * ((D - 1) + 1) := (Nat.mul_add _ _ _).symm
          _ = xs.length * D := by rw [h1]
      omega
    omega
  rw [Nat.mul_comm _ D, Nat.mul_comm _ D] at hlt_mul
  exact Nat.lt_of_mul_lt_mul_left hlt_mul

/-! ## 5. H4 refutations: dyadic coefficient rounding -/

/-- Dyadic upper rounding of rational `num / den` at shift `s`: `q = ceil(num * 2^s / den)`,
yielding approximate quote `ceil(q * basis / 2^s)`. -/
def dyadicUpperQuote (num den s basis : Nat) : Nat :=
  let q := ceilDiv (num * 2 ^ s) den
  ceilDiv (q * basis) (2 ^ s)

/-- H4 refutation (a): dyadic upper rounding has unbounded relative error!
For `c = 1/65536`, `s = 8`, `basis = 65536`: exact `c * basis = 1`, yet dyadic upper
rounding produces `256` (256x inflation!). -/
theorem h4_dyadic_relative_error_blowup :
    ceilDiv (1 * 65536) 65536 = 1 ∧
    dyadicUpperQuote 1 65536 8 65536 = 256 := by
  decide

/-- H4 refutation (b): dyadic upper rounding causes spurious `u64` refusal!
For `c = 4/3`, `s = 1`, `n = 3 * 2^62 - 1`: exact `ceil(4n/3) = U64_MAX` fits in `u64`,
yet dyadic upper rounding (`3/2`) gives `ceil(3n/2) > U64_MAX`! -/
theorem h4_dyadic_spurious_refusal :
    let n : Nat := 3 * 2 ^ 62 - 1
    ceilDiv (4 * n) 3 = U64_MAX ∧
    ceilDiv (4 * n) 3 ≤ U64_MAX ∧
    dyadicUpperQuote 4 3 1 n > U64_MAX := by
  decide

end CostCircuits.Arithmetic
