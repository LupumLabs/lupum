/-
The schedule calculus of consistency-proof checkpoints (S641, ruling
R-186).

 asked for the exact combinatorial content of the concatenation
defect `L(m,n) + L(n,p) - L(m,p)` and the checkpoint-placement
structure it induces. The verdict is a closed form, not an estimate,
and this module lands it over the S630 model with the S640 arithmetic
as substrate. Proof-length and defect quantities are stated
additively; predecessor coordinates still use natural subtraction.

`consistencyLength_concat` is the engine: two adjacent proof lengths
exceed the direct length by the adjacent-step price at the shared
checkpoint, minus one, plus the zero bits of the checkpoint
predecessor's low prefix cut at the nearer of its two mismatch
depths. The R-185 adjacent-step law is the price term, so the densest
schedule edge now has its first kernel consumer. `diffLen_trichotomy`
supplies the one comparison fact the cancellation needs: over an
ordered triple the outer mismatch depth is the larger adjacent depth,
and the adjacent depths never agree.

The placement calculus follows. `consistencyLength_step` is the
endpoint increment law: extending the endpoint by one adds a word
exactly when the old endpoint lies in the start's Fenwick block.
`consistencyLength_fenwick` is the normal form: every length is the
start's adjacent price plus the count of its strict Fenwick ancestors
below the end, with `Climbs` characterized by the block inequality
`t < a + 2 ^ v2(t)`. `consistencyLength_monge` is the convex
quadrangle inequality, whose specialization
`consistencyLength_defect_antitone` is the exact near-constancy of
the defect in the earlier boundary. `consistencyLength_scale` is
dyadic scale invariance. `chainMass_exact` prices every checkpoint
schedule word for word; `chainMass_insert_pow2` and
`chainMass_remove_not_pow2` are the exchange calculus behind the
power-ladder optimality, and `chainMass_ladder` realizes the free
aligned schedule at every budget the window's powers allow.

The min-max lane, the summatory lane, and every algorithmic frame
stay unbuilt by ruling R-186: pricing is mechanism, cadence is
operator policy (R-184). No hash assumption, no machine-width claim,
and no Rust-source claim enters any statement (rulings R-112 and
R-133).
-/
import MinervaOrder.HistoryTreeArithmetic

namespace MinervaOrder.HistoryTree

/-! ## The zero count

The number of clear bits among a fixed-width low prefix. This is the
digital statistic identifies as the variable part of the defect:
a Kummer-style digit deficit whose width is selected by the triple,
not by a fixed addition. -/

/-- The number of zero bits among the low `q` positions of `y`,
leading zeros inside the fixed width included. -/
def zeroCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | q + 1, y => (if y % 2 = 0 then 1 else 0) + zeroCount q (y / 2)

theorem zeroCount_zero (y : ℕ) : zeroCount 0 y = 0 := rfl

theorem zeroCount_succ (q y : ℕ) :
    zeroCount (q + 1) y = (if y % 2 = 0 then 1 else 0) + zeroCount q (y / 2) := rfl

/-- One halving peels one digit off a fixed-width prefix. -/
theorem mod_two_pow_succ (y q : ℕ) :
    y % 2 ^ (q + 1) = 2 * (y / 2 % 2 ^ q) + y % 2 := by
  have hp : (2 : ℕ) ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ]; ring
  rw [hp, Nat.mod_mul]
  omega

/-- The complement law: zero bits and set bits tile the prefix. -/
theorem zeroCount_popCount : ∀ q y, zeroCount q y + popCount (y % 2 ^ q) = q := by
  intro q
  induction q with
  | zero =>
    intro y
    rw [zeroCount_zero, pow_zero, Nat.mod_one, popCount_zero]
  | succ q ih =>
    intro y
    rw [zeroCount_succ, mod_two_pow_succ]
    have hrec := ih (y / 2)
    rcases Nat.mod_two_eq_zero_or_one y with he | ho
    · rw [he, if_pos rfl,
        popCount_even (by omega : (2 * (y / 2 % 2 ^ q) + 0) % 2 = 0),
        (by omega : (2 * (y / 2 % 2 ^ q) + 0) / 2 = y / 2 % 2 ^ q)]
      omega
    · rw [ho, if_neg (by omega),
        popCount_odd (by omega : (2 * (y / 2 % 2 ^ q) + 1) % 2 = 1),
        (by omega : (2 * (y / 2 % 2 ^ q) + 1) / 2 = y / 2 % 2 ^ q)]
      omega

/-- Widening the prefix can only expose more zeros. -/
theorem zeroCount_mono : ∀ q q' y, q ≤ q' → zeroCount q y ≤ zeroCount q' y := by
  intro q
  induction q with
  | zero =>
    intro q' y _
    rw [zeroCount_zero]
    omega
  | succ q ih =>
    intro q' y h
    obtain ⟨q'', rfl⟩ : ∃ q'', q' = q'' + 1 := ⟨q' - 1, by omega⟩
    rw [zeroCount_succ, zeroCount_succ]
    have := ih q'' (y / 2) (by omega)
    omega

/-- A prefix inside the trailing ones holds no zeros. -/
theorem zeroCount_trailingOnes : ∀ q y, q ≤ trailingOnes y → zeroCount q y = 0 := by
  intro q
  induction q with
  | zero =>
    intro y _
    rw [zeroCount_zero]
  | succ q ih =>
    intro y h
    have ho : y % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one y with he | ho
      · rw [trailingOnes_even he] at h
        omega
      · exact ho
    rw [trailingOnes_odd ho] at h
    rw [zeroCount_succ, if_neg (by omega), ih (y / 2) (by omega)]

/-- The prefix one past the trailing ones holds exactly the closing
zero. -/
theorem zeroCount_trailingOnes_succ : ∀ y, zeroCount (trailingOnes y + 1) y = 1 := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.mod_two_eq_zero_or_one y with he | ho
    · rw [trailingOnes_even he, zeroCount_succ, if_pos he, zeroCount_zero]
    · rw [trailingOnes_odd ho, zeroCount_succ, if_neg (by omega)]
      have := ih (y / 2) (by omega)
      omega

/-- A low prefix contains no zero exactly while it stays inside the trailing
ones. -/
theorem zeroCount_eq_zero_iff {q y : ℕ} :
    zeroCount q y = 0 ↔ q ≤ trailingOnes y := by
  constructor
  · intro countEq
    by_contra outside
    have boundaryLe : trailingOnes y + 1 ≤ q := by omega
    have monotone := zeroCount_mono (trailingOnes y + 1) q y boundaryLe
    rw [zeroCount_trailingOnes_succ y, countEq] at monotone
    omega
  · exact zeroCount_trailingOnes q y

/-! ## The mismatch-depth toolbox

`diffLen` comparison facts over ordered pairs and triples. The
trichotomy is the single lemma the defect cancellation spends. -/

theorem diffLen_pos {f s : ℕ} (h : f ≠ s) : 1 ≤ diffLen f s := by
  rw [diffLen_ne h]
  omega

/-- Any pair agrees above its mismatch depth. -/
theorem diffLen_agree (f s : ℕ) :
    f / 2 ^ diffLen f s = s / 2 ^ diffLen f s := by
  have key : ∀ n f s, f + s ≤ n → f / 2 ^ diffLen f s = s / 2 ^ diffLen f s := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f s hn
      by_cases h : f = s
      · subst h
        rfl
      · rw [diffLen_ne h, ← div_two_div_pow, ← div_two_div_pow]
        exact ih (f / 2 + s / 2) (by omega) (f / 2) (s / 2) (le_refl _)
  exact key (f + s) f s (le_refl _)

/-- Depth at most `r` is exact agreement of the `r`-shifted
prefixes. -/
theorem diffLen_le_iff : ∀ r f s, diffLen f s ≤ r ↔ f / 2 ^ r = s / 2 ^ r := by
  intro r
  induction r with
  | zero =>
    intro f s
    rw [pow_zero, Nat.div_one, Nat.div_one]
    constructor
    · intro h
      by_contra hne
      have := diffLen_pos hne
      omega
    · intro h
      subst h
      rw [diffLen_self]
  | succ r ih =>
    intro f s
    by_cases h : f = s
    · subst h
      rw [diffLen_self]
      simp
    · rw [diffLen_ne h, ← div_two_div_pow, ← div_two_div_pow]
      have hrec := ih (f / 2) (s / 2)
      constructor
      · intro h1
        exact hrec.mp (by omega)
      · intro h1
        have := hrec.mpr h1
        omega

/-- The ordered-triple bit geometry: the outer mismatch depth is the
larger adjacent depth, and the adjacent depths never agree. -/
theorem diffLen_trichotomy : ∀ z x y, x < y → y < z →
    diffLen x z = max (diffLen x y) (diffLen y z) ∧
      diffLen x y ≠ diffLen y z := by
  intro z
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    intro x y hxy hyz
    rw [diffLen_ne (by omega : x ≠ y), diffLen_ne (by omega : y ≠ z),
      diffLen_ne (by omega : x ≠ z)]
    rcases Nat.lt_or_ge (x / 2) (y / 2) with h1 | h1
    · rcases Nat.lt_or_ge (y / 2) (z / 2) with h2 | h2
      · -- both halves stay strict: recurse
        obtain ⟨hmax, hne⟩ := ih (z / 2) (by omega) (x / 2) (y / 2) h1 h2
        omega
      · -- the upper halves merge: the right depth bottoms out at one
        have h2' : y / 2 = z / 2 := by omega
        rw [h2', diffLen_self]
        have hpos := diffLen_pos (by omega : x / 2 ≠ z / 2)
        omega
    · -- the lower halves merge: the left depth bottoms out at one
      have h1' : x / 2 = y / 2 := by omega
      have h2 : y / 2 < z / 2 := by omega
      rw [h1', diffLen_self]
      have hpos := diffLen_pos (by omega : y / 2 ≠ z / 2)
      omega

/-- The mismatch depth is antitone in the lower index. -/
theorem diffLen_antitone {x x' y : ℕ} (h1 : x ≤ x') (h2 : x' < y) :
    diffLen x' y ≤ diffLen x y := by
  rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
  · exact le_refl _
  · have := diffLen_trichotomy y x x' hlt h2
    omega

/-- Incrementing a predecessor closes its trailing-one run and carries into
the next quotient digit. -/
theorem succ_trailingOnes_factorization {b : ℕ} (h : 1 ≤ b) :
    b = 2 ^ trailingOnes (b - 1) *
      ((b - 1) / 2 ^ trailingOnes (b - 1) + 1) := by
  have hdec := trailingOnes_decompose (b - 1)
  have hpow : (0 : ℕ) < 2 ^ trailingOnes (b - 1) := by positivity
  omega

/-- The predecessor pair mismatches through the trailing ones and the
closing zero, exactly. -/
theorem diffLen_pred_succ {b : ℕ} (h : 1 ≤ b) :
    diffLen (b - 1) b = trailingOnes (b - 1) + 1 := by
  have hsplit := diffLen_trailingOnes (b - 1) b (by omega)
  have hfe := shiftRight_trailingOnes_even (b - 1)
  set t := trailingOnes (b - 1) with ht
  set f := (b - 1) / 2 ^ t with hf
  have hpow : (0 : ℕ) < 2 ^ t := by positivity
  have hb := succ_trailingOnes_factorization h
  rw [← ht, ← hf] at hb
  have hdivb : b / 2 ^ t = f + 1 := by
    rw [hb, Nat.mul_div_cancel_left _ hpow]
  have hinner : diffLen f (f + 1) = 1 := by
    rw [diffLen_ne (by omega), (by omega : (f + 1) / 2 = f / 2), diffLen_self]
  rw [hsplit, hdivb, hinner]

/-! ## The population-count split -/

/-- Set bits split across any prefix boundary. -/
theorem popCount_split : ∀ q y,
    popCount y = popCount (y % 2 ^ q) + popCount (y / 2 ^ q) := by
  intro q
  induction q with
  | zero =>
    intro y
    rw [pow_zero, Nat.mod_one, Nat.div_one, popCount_zero]
    omega
  | succ q ih =>
    intro y
    rw [mod_two_pow_succ, ← div_two_div_pow]
    have hrec := ih (y / 2)
    rcases Nat.mod_two_eq_zero_or_one y with he | ho
    · rw [popCount_even he, he,
        popCount_even (by omega : (2 * (y / 2 % 2 ^ q) + 0) % 2 = 0),
        (by omega : (2 * (y / 2 % 2 ^ q) + 0) / 2 = y / 2 % 2 ^ q)]
      omega
    · rw [popCount_odd ho, ho,
        popCount_odd (by omega : (2 * (y / 2 % 2 ^ q) + 1) % 2 = 1),
        (by omega : (2 * (y / 2 % 2 ^ q) + 1) / 2 = y / 2 % 2 ^ q)]
      omega

/-- The trailing ones carry their own count of set bits. -/
theorem popCount_trailingOnes : ∀ y,
    popCount y = trailingOnes y + popCount (y / 2 ^ trailingOnes y) := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.mod_two_eq_zero_or_one y with he | ho
    · rw [trailingOnes_even he, pow_zero, Nat.div_one]
      omega
    · rw [popCount_odd ho, trailingOnes_odd ho, ← div_two_div_pow]
      have := ih (y / 2) (by omega)
      omega

/-! ## The closed form in mismatch coordinates -/

/-- The S640 closed form respelled through `diffLen`: the offset/XOR
statement with the mismatch depth named directly. -/
theorem consistencyLength_offset {m n : ℕ} (h1 : 1 ≤ m) (h2 : m < n) :
    trailingOnes (m - 1) + consistencyLength m n =
      (if pow2 m then 0 else 1) +
        (diffLen (m - 1) (n - 1) +
          popCount ((n - 1) / 2 ^ diffLen (m - 1) (n - 1))) := by
  have h := consistencyLength_closed_xor h1 h2
  rwa [← diffLen_eq_bitlen_xor] at h

/-- The adjacent step in predecessor coordinates: its price plus the
trailing ones of `n - 1` is the seed indicator plus one plus the set
bits of `n - 1`. This is the bridge between the R-185 adjacent-step
law and the defect. -/
theorem consistencyLength_succ_pred {n : ℕ} (h : 1 ≤ n) :
    trailingOnes (n - 1) + consistencyLength n (n + 1) =
      (if pow2 n then 0 else 1) + (1 + popCount (n - 1)) := by
  rw [consistencyLength_succ h, succ_div_trailingZeros_eq h]
  have hpc : popCount ((n - 1) / 2 ^ trailingOnes (n - 1) + 1) =
      popCount ((n - 1) / 2 ^ trailingOnes (n - 1)) + 1 :=
    popCount_succ_even (shiftRight_trailingOnes_even (n - 1))
  have hto := popCount_trailingOnes (n - 1)
  rw [hpc]
  omega

/-- The exact concatenation law. Two adjacent proof lengths
exceed the direct length by the adjacent-step price at the shared
checkpoint, minus one, plus the zero bits of the checkpoint
predecessor's low prefix cut at the nearer mismatch depth. The
power-of-two zero set, the two-word gap, and the near-constancy in
the earlier boundary are all corollaries of this one equation. -/
theorem consistencyLength_concat {m n p : ℕ} (h1 : 1 ≤ m) (h2 : m < n) (h3 : n < p) :
    consistencyLength m n + consistencyLength n p + 1 =
      consistencyLength m p + consistencyLength n (n + 1) +
        zeroCount (min (diffLen (m - 1) (n - 1)) (diffLen (n - 1) (p - 1)))
          (n - 1) := by
  have hxy := consistencyLength_offset h1 h2
  have hyz := consistencyLength_offset (by omega : 1 ≤ n) h3
  have hxz := consistencyLength_offset h1 (by omega : m < p)
  have hstep := consistencyLength_succ_pred (by omega : 1 ≤ n)
  obtain ⟨hmax, hne⟩ :=
    diffLen_trichotomy (p - 1) (m - 1) (n - 1) (by omega) (by omega)
  set α := diffLen (m - 1) (n - 1) with hα
  set β := diffLen (n - 1) (p - 1) with hβ
  rcases Nat.lt_or_ge α β with hlt | hge
  · -- the near boundary is on the left: the outer depth is β
    have hγ : diffLen (m - 1) (p - 1) = β := by omega
    have hmin : min α β = α := by omega
    have hzc := zeroCount_popCount α (n - 1)
    have hps := popCount_split α (n - 1)
    rw [hγ] at hxz
    rw [hmin]
    split_ifs at hxy hyz hxz hstep <;> omega
  · -- the near boundary is on the right: the outer depth is α
    have hβlt : β < α := by omega
    have hγ : diffLen (m - 1) (p - 1) = α := by omega
    have hmin : min α β = β := by omega
    have hzc := zeroCount_popCount β (n - 1)
    have hps := popCount_split β (n - 1)
    -- above the right boundary the midpoint and endpoint agree
    have hagree : (n - 1) / 2 ^ β = (p - 1) / 2 ^ β := by
      have := diffLen_agree (n - 1) (p - 1)
      rwa [← hβ] at this
    have hup : (n - 1) / 2 ^ α = (p - 1) / 2 ^ α := by
      have e1 : (n - 1) / 2 ^ β / 2 ^ (α - β) = (n - 1) / 2 ^ α := by
        rw [div_pow_div, (by omega : β + (α - β) = α)]
      have e2 : (p - 1) / 2 ^ β / 2 ^ (α - β) = (p - 1) / 2 ^ α := by
        rw [div_pow_div, (by omega : β + (α - β) = α)]
      rw [← e1, ← e2, hagree]
    rw [hγ, ← hup] at hxz
    rw [← hagree] at hyz
    rw [hmin]
    split_ifs at hxy hyz hxz hstep <;> omega

/-! ## The endpoint increment law -/

/-- Crossing an endpoint adds one word exactly when the old endpoint
lies inside the start's Fenwick block: `b < a + 2 ^ v2(b)`. -/
theorem consistencyLength_step {a b : ℕ} (h1 : 1 ≤ a) (h2 : a < b) :
    consistencyLength a (b + 1) =
      consistencyLength a b +
        (if b < a + 2 ^ trailingZeros b then 1 else 0) := by
  have hmain := consistencyLength_concat h1 h2 (by omega : b < b + 1)
  rw [(by omega : b + 1 - 1 = b)] at hmain
  have hto := trailingZeros_succ_pred b (by omega)
  have hd1 := diffLen_pred_succ (by omega : 1 ≤ b)
  set t := trailingOnes (b - 1) with ht
  set f := (b - 1) / 2 ^ t with hf
  set d := diffLen (a - 1) (b - 1) with hd
  have hpow : (0 : ℕ) < 2 ^ t := by positivity
  have hb := succ_trailingOnes_factorization (by omega : 1 ≤ b)
  rw [← ht, ← hf] at hb
  have hbexp : 2 ^ t * (f + 1) = f * 2 ^ t + 2 ^ t := by ring
  rw [hto]
  rcases Nat.lt_or_ge t d with hgt | hle
  · -- the boundaries disagree above the strip: the closing zero pays
    have hmin : min d (diffLen (b - 1) b) = t + 1 := by
      rw [hd1]
      omega
    have hzc : zeroCount (t + 1) (b - 1) = 1 := by
      have := zeroCount_trailingOnes_succ (b - 1)
      rwa [← ht] at this
    rw [hmin, hzc] at hmain
    -- the old endpoint lies beyond the start's block
    have hne : (a - 1) / 2 ^ t ≠ f := by
      intro hc
      have hle' : diffLen (a - 1) (b - 1) ≤ t :=
        (diffLen_le_iff t (a - 1) (b - 1)).mpr (by omega)
      omega
    have hlow : (a - 1) / 2 ^ t < f :=
      lt_of_le_of_ne (by rw [hf]; exact Nat.div_le_div_right (by omega)) hne
    have hdm := Nat.div_add_mod (a - 1) (2 ^ t)
    have hmod : (a - 1) % 2 ^ t < 2 ^ t := Nat.mod_lt _ hpow
    have hmul : 2 ^ t * ((a - 1) / 2 ^ t) + 2 ^ t ≤ 2 ^ t * f := by
      calc 2 ^ t * ((a - 1) / 2 ^ t) + 2 ^ t
          = 2 ^ t * ((a - 1) / 2 ^ t + 1) := by ring
        _ ≤ 2 ^ t * f := Nat.mul_le_mul (le_refl _) (by omega)
    have hbexp' : 2 ^ t * (f + 1) = 2 ^ t * f + 2 ^ t := by ring
    rw [if_neg (by omega)]
    omega
  · -- the boundaries agree above the strip: no zero enters
    have hmin : min d (diffLen (b - 1) b) = d := by
      rw [hd1]
      omega
    have hzc : zeroCount d (b - 1) = 0 := zeroCount_trailingOnes d (b - 1) (by omega)
    rw [hmin, hzc] at hmain
    -- the old endpoint lies inside the start's block
    have heq : (a - 1) / 2 ^ t = f := by
      have := (diffLen_le_iff t (a - 1) (b - 1)).mp (by omega)
      omega
    have hge' : f * 2 ^ t ≤ a - 1 := by
      rw [← heq]
      exact Nat.div_mul_le_self _ _
    rw [if_pos (by omega)]
    omega

/-! ## The convex quadrangle inequality -/

/-- The convex Monge law: interleaved intervals never beat nested
ones. This is the exact-link-path structure of min-sum placement. -/
theorem consistencyLength_monge : ∀ d a b c, 1 ≤ a → a ≤ b → b < c → c ≤ d →
    consistencyLength a d + consistencyLength b c ≤
      consistencyLength a c + consistencyLength b d := by
  intro d
  induction d with
  | zero =>
    intro a b c h1 hab hbc hcd
    omega
  | succ d ih =>
    intro a b c h1 hab hbc hcd
    rcases Nat.eq_or_lt_of_le hcd with rfl | hlt
    · omega
    · have hstep_a := consistencyLength_step h1 (by omega : a < d)
      have hstep_b := consistencyLength_step (by omega : 1 ≤ b) (by omega : b < d)
      have hrec := ih a b c h1 hab hbc (by omega)
      rw [hstep_a, hstep_b]
      split_ifs <;> omega

/-- The defect is antitone in the earlier boundary: the exact form of
the census near-constancy, one Monge specialization. -/
theorem consistencyLength_defect_antitone {m m' n p : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ m')
    (h3 : m' < n) (h4 : n < p) :
    consistencyLength m p + consistencyLength m' n ≤
      consistencyLength m n + consistencyLength m' p :=
  consistencyLength_monge p m m' n h1 h2 h3 (by omega)

/-! ## The Fenwick chain

The parent map `a + lowbit a`, its strict ancestor relation, and the
block characterization. The count of ancestors below the endpoint is
the whole endpoint dependence of the proof length. -/

/-- The Fenwick parent: add the lowest set bit. -/
def fenwickStep (a : ℕ) : ℕ := a + 2 ^ trailingZeros a

theorem fenwickStep_def (a : ℕ) : fenwickStep a = a + 2 ^ trailingZeros a := rfl

theorem lt_fenwickStep (a : ℕ) : a < fenwickStep a := by
  have : (0 : ℕ) < 2 ^ trailingZeros a := by positivity
  rw [fenwickStep_def]
  omega

/-- Trailing zeros of a two-power multiple stack. -/
theorem trailingZeros_two_pow_mul (k : ℕ) {x : ℕ} (hx : x ≠ 0) :
    trailingZeros (2 ^ k * x) = k + trailingZeros x := by
  induction k with
  | zero => rw [pow_zero, one_mul, Nat.zero_add]
  | succ k ih =>
    have hp : (2 : ℕ) ^ (k + 1) * x = 2 * (2 ^ k * x) := by rw [pow_succ]; ring
    have hne : 2 ^ k * x ≠ 0 := by positivity
    rw [hp, trailingZeros_even (by omega) (by omega),
      (by omega : 2 * (2 ^ k * x) / 2 = 2 ^ k * x), ih]
    omega

/-- The Fenwick parent exposes the carry above the lowest set bit. -/
theorem fenwickStep_factorization {a : ℕ} (h : a ≠ 0) :
    fenwickStep a =
      2 ^ (trailingZeros a + 1) *
        ((a / 2 ^ trailingZeros a + 1) / 2) := by
  have hdec := trailingZeros_decompose h
  have hodd := shiftRight_trailingZeros_odd h
  set s := trailingZeros a with hs
  set u := a / 2 ^ s with hu
  have h2 : (2 : ℕ) ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
  have h3 : u + 1 = 2 * ((u + 1) / 2) := by omega
  have hmul : 2 ^ s * (u + 1) = 2 ^ s * u + 2 ^ s := by ring
  rw [fenwickStep_def, ← hs]
  calc
    a + 2 ^ s = 2 ^ s * (u + 1) := by omega
    _ = 2 ^ s * (2 * ((u + 1) / 2)) := by rw [← h3]
    _ = 2 ^ (s + 1) * ((u + 1) / 2) := by rw [h2]; ring

/-- The parent strictly gains trailing zeros: the carry closes the
lowest set bit. -/
theorem trailingZeros_fenwickStep {a : ℕ} (h : a ≠ 0) :
    trailingZeros a + 1 ≤ trailingZeros (fenwickStep a) := by
  have hdec := trailingZeros_decompose h
  set s := trailingZeros a with hs
  set u := a / 2 ^ s with hu
  have hu1 : u ≠ 0 := by
    intro hc
    rw [hc, Nat.mul_zero] at hdec
    omega
  have hstep := fenwickStep_factorization h
  rw [← hs, ← hu] at hstep
  have hFa := lt_fenwickStep a
  have hhalf : (u + 1) / 2 ≠ 0 := by
    intro hc
    rw [hc, Nat.mul_zero] at hstep
    omega
  rw [hstep, trailingZeros_two_pow_mul (s + 1) hhalf]
  omega

/-- Taking a Fenwick parent preserves membership in a containing low-bit block. -/
theorem fenwickStep_preserves_block {origin a : ℕ} (ha : a ≠ 0)
    (hblock : a < origin + 2 ^ trailingZeros a) :
    fenwickStep a < origin + 2 ^ trailingZeros (fenwickStep a) := by
  have hz := trailingZeros_fenwickStep ha
  have hmono : (2 : ℕ) ^ (trailingZeros a + 1) ≤
      2 ^ trailingZeros (fenwickStep a) :=
    Nat.pow_le_pow_right (by omega) hz
  have hp : (2 : ℕ) ^ (trailingZeros a + 1) =
      2 * 2 ^ trailingZeros a := by
    rw [pow_succ]
    ring
  have hstep := fenwickStep_def a
  omega

/-- The strict Fenwick ancestors of `a`: the iterated parent chain. -/
inductive Climbs (a : ℕ) : ℕ → Prop
  | parent : Climbs a (fenwickStep a)
  | step {t : ℕ} : Climbs a t → Climbs a (fenwickStep t)

theorem Climbs.lt {a t : ℕ} (h : Climbs a t) : a < t := by
  induction h with
  | parent => exact lt_fenwickStep a
  | step _ ih => exact lt_trans ih (lt_fenwickStep _)

theorem Climbs.fenwickStep_le {a t : ℕ} (h : Climbs a t) : fenwickStep a ≤ t := by
  induction h with
  | parent => exact le_refl _
  | step _ ih => exact le_trans ih (le_of_lt (lt_fenwickStep _))

/-- Every ancestor's block contains the start: trailing zeros grow
along the chain, so each step stays inside one fresh block. -/
theorem Climbs.block {a t : ℕ} (h1 : 1 ≤ a) (h : Climbs a t) :
    t < a + 2 ^ trailingZeros t := by
  induction h with
  | parent =>
    exact fenwickStep_preserves_block (by omega) (by
      have : (0 : ℕ) < 2 ^ trailingZeros a := by positivity
      omega)
  | @step t ht ih =>
    exact fenwickStep_preserves_block (by
      have := Climbs.lt ht
      omega) ih

/-- A chain from the parent extends to a chain from the start. -/
theorem Climbs.extend {a t : ℕ} (h : Climbs (fenwickStep a) t) : Climbs a t := by
  induction h with
  | parent => exact Climbs.step Climbs.parent
  | step _ ih => exact Climbs.step ih

/-- A chain either stops at the parent or passes through it. -/
theorem Climbs.split {a t : ℕ} (h : Climbs a t) :
    t = fenwickStep a ∨ Climbs (fenwickStep a) t := by
  induction h with
  | parent => exact Or.inl rfl
  | step _ ih =>
    rcases ih with rfl | h'
    · exact Or.inr Climbs.parent
    · exact Or.inr (Climbs.step h')

/-- The backward half of the block characterization: a target inside
the block is reached, because the parent can neither leave the block
nor skip past its aligned interior. -/
theorem climbs_of_block : ∀ gap a t, t ≤ a + gap → 1 ≤ a → a < t →
    t < a + 2 ^ trailingZeros t → Climbs a t := by
  intro gap
  induction gap using Nat.strong_induction_on with
  | _ gap ih =>
    intro a t hgap ha hat hblock
    have ht0 : t ≠ 0 := by omega
    have ha0 : a ≠ 0 := by omega
    have hdect := trailingZeros_decompose ht0
    have hdeca := trailingZeros_decompose ha0
    have hodda := shiftRight_trailingZeros_odd ha0
    set r := trailingZeros t with hr
    set s := trailingZeros a with hs
    set u := a / 2 ^ s with hu
    have hposr : (0 : ℕ) < 2 ^ r := by positivity
    have hposs : (0 : ℕ) < 2 ^ s := by positivity
    have hbr : (2 : ℕ) ^ r = 2 ^ trailingZeros t := by rw [hr]
    have hF : fenwickStep a = a + 2 ^ s := by rw [fenwickStep_def, ← hs]
    -- the start sits strictly inside a length-`2 ^ r` block: `s < r`
    have hsr : s < r := by
      by_contra hc
      have hdvda : 2 ^ r ∣ a :=
        dvd_trans (pow_dvd_pow 2 (by omega : r ≤ s)) ⟨u, hdeca⟩
      have hdvdt : 2 ^ r ∣ t := ⟨t / 2 ^ r, hdect⟩
      have hdvd : 2 ^ r ∣ t - a := Nat.dvd_sub hdvdt hdvda
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    -- the parent lands on a multiple of `2 ^ (s + 1)` and the block
    -- interior holds no such multiple beyond `t`
    have hstep : fenwickStep a ≤ t := by
      by_contra hc
      have hdvds : 2 ^ (s + 1) ∣ fenwickStep a := by
        refine ⟨(u + 1) / 2, ?_⟩
        have factorization := fenwickStep_factorization ha0
        rw [← hs, ← hu] at factorization
        exact factorization
      have hdvdt : 2 ^ (s + 1) ∣ t :=
        dvd_trans (pow_dvd_pow 2 (by omega : s + 1 ≤ r)) ⟨t / 2 ^ r, hdect⟩
      have hdvd : 2 ^ (s + 1) ∣ fenwickStep a - t := Nat.dvd_sub hdvds hdvdt
      have hle := Nat.le_of_dvd (by omega) hdvd
      have hp : (2 : ℕ) ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
      omega
    rcases Nat.eq_or_lt_of_le hstep with heq | hlt
    · rw [← heq]
      exact Climbs.parent
    · have hFa := lt_fenwickStep a
      exact Climbs.extend (ih (t - fenwickStep a) (by omega) (fenwickStep a) t
        (by omega) (by omega) hlt (by omega))

/-- The block characterization: `t` is a strict Fenwick ancestor of
`a` exactly when the block `(t - lowbit t, t]` contains `a`. -/
theorem climbs_iff {a t : ℕ} (h1 : 1 ≤ a) (h2 : a < t) :
    Climbs a t ↔ t < a + 2 ^ trailingZeros t :=
  ⟨Climbs.block h1, fun h => climbs_of_block (t - a) a t (by omega) h1 h2 h⟩

/-- The number of strict Fenwick ancestors of `a` strictly below
`b`. -/
def climbCount (a b : ℕ) : ℕ :=
  if h : fenwickStep a < b then climbCount (fenwickStep a) b + 1 else 0
termination_by b - a
decreasing_by
  have := lt_fenwickStep a
  omega

theorem climbCount_stop {a b : ℕ} (h : ¬fenwickStep a < b) : climbCount a b = 0 := by
  rw [climbCount, dif_neg h]

theorem climbCount_go {a b : ℕ} (h : fenwickStep a < b) :
    climbCount a b = climbCount (fenwickStep a) b + 1 := by
  rw [climbCount, dif_pos h]

/-- The counting law: extending the bound by one admits exactly the
ancestors whose block contains the start. -/
theorem climbCount_succ : ∀ gap a b, b ≤ a + gap → 1 ≤ a → a < b →
    climbCount a (b + 1) =
      climbCount a b + (if b < a + 2 ^ trailingZeros b then 1 else 0) := by
  intro gap
  induction gap using Nat.strong_induction_on with
  | _ gap ih =>
    intro a b hgap h1 h2
    rcases Nat.lt_trichotomy (fenwickStep a) b with hlt | heq | hgt
    · -- the parent is below the bound: recurse; the entrants agree
      rw [climbCount_go (by omega : fenwickStep a < b + 1), climbCount_go hlt]
      have hFa := lt_fenwickStep a
      have hrec := ih (b - fenwickStep a) (by omega) (fenwickStep a) b
        (by omega) (by omega) hlt
      rw [hrec]
      by_cases hcl : Climbs a b
      · have hcl' : Climbs (fenwickStep a) b := by
          rcases Climbs.split hcl with rfl | h'
          · omega
          · exact h'
        rw [if_pos ((climbs_iff h1 h2).mp hcl),
          if_pos ((climbs_iff (by omega) hlt).mp hcl')]
      · have hcl' : ¬Climbs (fenwickStep a) b := fun h' => hcl (Climbs.extend h')
        rw [if_neg (fun h => hcl ((climbs_iff h1 h2).mpr h)),
          if_neg (fun h => hcl' ((climbs_iff (by omega) hlt).mpr h))]
    · -- the parent is the bound: it is the one entrant
      have hstop : ¬fenwickStep b < b + 1 := by
        have := lt_fenwickStep b
        omega
      have hcl : Climbs a b := heq ▸ Climbs.parent
      rw [climbCount_go (by omega : fenwickStep a < b + 1), heq,
        climbCount_stop hstop, climbCount_stop (by omega),
        if_pos ((climbs_iff h1 h2).mp hcl)]
    · -- the parent overshoots: nothing enters
      have hcl : ¬Climbs a b := fun h => by
        have := Climbs.fenwickStep_le h
        omega
      rw [climbCount_stop (by omega), climbCount_stop (by omega),
        if_neg (fun h => hcl ((climbs_iff h1 h2).mpr h))]

/-- Proof length and strict-ancestor count have the same endpoint increment. -/
theorem consistencyLength_climbCount_step {a b : ℕ} (h1 : 1 ≤ a) (h2 : a < b) :
    consistencyLength a (b + 1) + climbCount a b =
      consistencyLength a b + climbCount a (b + 1) := by
  rw [consistencyLength_step h1 h2,
    climbCount_succ (b - a) a b (by omega) h1 h2]
  omega

/-- The Fenwick normal form: every proof length is the
adjacent-step price at the start plus the number of strict Fenwick
ancestors of the start below the end. The whole endpoint dependence
is one ancestor count. -/
theorem consistencyLength_fenwick {a b : ℕ} (h1 : 1 ≤ a) (h2 : a < b) :
    consistencyLength a b = consistencyLength a (a + 1) + climbCount a b := by
  induction b, h2 using Nat.le_induction with
  | base =>
    have hstop : ¬fenwickStep a < a + 1 := by
      have := lt_fenwickStep a
      omega
    rw [Nat.succ_eq_add_one, climbCount_stop hstop]
    omega
  | succ b hb ih =>
    have hstep := consistencyLength_climbCount_step h1 hb
    omega

/-! ## Scale invariance -/

theorem trailingZeros_double {a : ℕ} (h : a ≠ 0) :
    trailingZeros (2 * a) = trailingZeros a + 1 := by
  rw [trailingZeros_even (by omega) (by omega), (by omega : 2 * a / 2 = a)]

theorem pow2_double {a : ℕ} (h : 1 ≤ a) : pow2 (2 * a) ↔ pow2 a := by
  rw [pow2_def, pow2_def]
  constructor
  · rintro ⟨q, hq⟩
    have hq1 : q ≠ 0 := by
      intro hc
      subst hc
      rw [pow_zero] at hq
      omega
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have hp : (2 : ℕ) ^ (q' + 1) = 2 * 2 ^ q' := by rw [pow_succ]; ring
    exact ⟨q', by omega⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q + 1, by rw [pow_succ]; ring⟩

theorem fenwickStep_double {a : ℕ} (h : a ≠ 0) :
    fenwickStep (2 * a) = 2 * fenwickStep a := by
  rw [fenwickStep_def, fenwickStep_def, trailingZeros_double h, pow_succ]
  ring

theorem climbCount_double : ∀ gap a b, b ≤ a + gap → 1 ≤ a →
    climbCount (2 * a) (2 * b) = climbCount a b := by
  intro gap
  induction gap using Nat.strong_induction_on with
  | _ gap ih =>
    intro a b hgap h1
    by_cases hlt : fenwickStep a < b
    · have hFa := lt_fenwickStep a
      rw [climbCount_go hlt,
        climbCount_go (by rw [fenwickStep_double (by omega : a ≠ 0)]; omega),
        fenwickStep_double (by omega : a ≠ 0),
        ih (b - fenwickStep a) (by omega) (fenwickStep a) b (by omega) (by omega)]
    · rw [climbCount_stop hlt,
        climbCount_stop (by rw [fenwickStep_double (by omega : a ≠ 0)]; omega)]

theorem consistencyLength_succ_double {a : ℕ} (h : 1 ≤ a) :
    consistencyLength (2 * a) (2 * a + 1) = consistencyLength a (a + 1) := by
  rw [consistencyLength_succ (by omega : 1 ≤ 2 * a), consistencyLength_succ h,
    trailingZeros_double (by omega : a ≠ 0)]
  have hp : (2 : ℕ) ^ (trailingZeros a + 1) = 2 * 2 ^ trailingZeros a := by
    rw [pow_succ]; ring
  have hdiv : 2 * a / 2 ^ (trailingZeros a + 1) = a / 2 ^ trailingZeros a := by
    rw [hp, Nat.mul_div_mul_left _ _ (by omega : (0 : ℕ) < 2)]
  rw [hdiv]
  by_cases hp2 : pow2 a
  · rw [if_pos hp2, if_pos ((pow2_double h).mpr hp2)]
  · rw [if_neg hp2, if_neg (fun hc => hp2 ((pow2_double h).mp hc))]

/-- Doubling both endpoints preserves the proof length: the adjacent
price and the ancestor count both scale. -/
theorem consistencyLength_double {a b : ℕ} (h1 : 1 ≤ a) (h2 : a < b) :
    consistencyLength (2 * a) (2 * b) = consistencyLength a b := by
  rw [consistencyLength_fenwick (by omega : 1 ≤ 2 * a) (by omega : 2 * a < 2 * b),
    consistencyLength_fenwick h1 h2, consistencyLength_succ_double h1,
    climbCount_double (b - a) a b (by omega) h1]

/-- Dyadic scale invariance at every exponent. -/
theorem consistencyLength_scale (s : ℕ) {a b : ℕ} (h1 : 1 ≤ a) (h2 : a < b) :
    consistencyLength (2 ^ s * a) (2 ^ s * b) = consistencyLength a b := by
  induction s with
  | zero => rw [pow_zero, one_mul, one_mul]
  | succ s ih =>
    have hpa : (2 : ℕ) ^ (s + 1) * a = 2 * (2 ^ s * a) := by rw [pow_succ]; ring
    have hpb : (2 : ℕ) ^ (s + 1) * b = 2 * (2 ^ s * b) := by rw [pow_succ]; ring
    have hpos : (0 : ℕ) < 2 ^ s := by positivity
    rw [hpa, hpb, consistencyLength_double
      (Nat.one_le_iff_ne_zero.mpr (by positivity))
      (mul_lt_mul_of_pos_left h2 hpos), ih]

/-! ## The exact schedule price -/

/-- The exact concatenation price of one internal checkpoint against
its predecessor and the schedule's final endpoint: the adjacent-step
price plus the selected zero count. -/
def checkpointPrice (prev n z : ℕ) : ℕ :=
  consistencyLength n (n + 1) +
    zeroCount (min (diffLen (prev - 1) (n - 1)) (diffLen (n - 1) (z - 1))) (n - 1)

/-- The total concatenation price of a schedule's internal
checkpoints, folded left to right. -/
def schedulePrice : ℕ → List ℕ → ℕ → ℕ
  | _, [], _ => 0
  | prev, n :: rest, z => checkpointPrice prev n z + schedulePrice n rest z

/-- The exact storage law: the persisted mass of a checkpoint
chain, plus one word per internal checkpoint, is the direct length
plus the total checkpoint price. Every schedule is priced word for
word; the S636 telescoping bounds are corollaries. -/
theorem chainMass_exact : ∀ (rest : List ℕ) (a z : ℕ), 1 ≤ a →
    List.IsChain (· < ·) (a :: rest ++ [z]) →
    chainMass (a :: rest ++ [z]) + rest.length =
      consistencyLength a z + schedulePrice a rest z := by
  intro rest
  induction rest with
  | nil =>
    intro a z h1 _
    simp [chainMass, schedulePrice]
  | cons b rest' ih =>
    intro a z h1 hchain
    rw [List.cons_append] at hchain
    obtain ⟨hab, hchain'⟩ := List.isChain_cons_cons.mp hchain
    have hbz : b < z := lt_of_isChain_concat rest' b z hchain'
    have hrec := ih b z (by omega) hchain'
    have hconcat := consistencyLength_concat h1 hab hbz
    have hM : chainMass (a :: (b :: rest') ++ [z]) =
        consistencyLength a b + chainMass (b :: rest' ++ [z]) := rfl
    have hP : schedulePrice a (b :: rest') z =
        checkpointPrice a b z + schedulePrice b rest' z := rfl
    unfold checkpointPrice at hP
    rw [hM, hP]
    simp only [List.length_cons]
    omega

/-! ## The exchange calculus

Insertion of an aligned checkpoint is free; removal of a nonaligned
checkpoint saves at least two words. These two moves generate the
power-ladder optimality: any budget's optimum keeps every internal
power of two it can hold. -/

theorem chainMass_singleton (a : ℕ) : chainMass [a] = 0 := rfl

theorem chainMass_append : ∀ (xs : List ℕ) (a : ℕ) (ys : List ℕ),
    chainMass (xs ++ a :: ys) = chainMass (xs ++ [a]) + chainMass (a :: ys) := by
  intro xs
  induction xs with
  | nil =>
    intro a ys
    rw [List.nil_append, List.nil_append, chainMass_singleton]
    omega
  | cons x xs' ih =>
    intro a ys
    cases xs' with
    | nil =>
      rw [List.cons_append, List.nil_append, chainMass_cons,
        List.cons_append, List.nil_append, chainMass_cons, chainMass_singleton]
      omega
    | cons x' xs'' =>
      have hihs := ih a ys
      simp only [List.cons_append] at hihs ⊢
      rw [chainMass_cons, chainMass_cons, hihs]
      omega

/-- Inserting a power-of-two checkpoint into the edge that crosses it
leaves the mass unchanged. -/
theorem chainMass_insert_pow2 (xs ys : List ℕ) {a c b : ℕ} (h1 : 1 ≤ a) (h2 : a < c)
    (h3 : c < b) (hc : pow2 c) :
    chainMass (xs ++ a :: c :: b :: ys) = chainMass (xs ++ a :: b :: ys) := by
  rw [chainMass_append xs a (c :: b :: ys), chainMass_append xs a (b :: ys),
    chainMass_cons, chainMass_cons, chainMass_cons]
  have := (consistencyLength_additive_iff h1 h2 h3).mpr hc
  omega

/-- Removing a nonaligned checkpoint merges its two edges and saves
at least two words. -/
theorem chainMass_remove_not_pow2 (xs ys : List ℕ) {a c b : ℕ} (h1 : 1 ≤ a)
    (h2 : a < c) (h3 : c < b) (hc : ¬pow2 c) :
    chainMass (xs ++ a :: b :: ys) + 2 ≤ chainMass (xs ++ a :: c :: b :: ys) := by
  rw [chainMass_append xs a (c :: b :: ys), chainMass_append xs a (b :: ys),
    chainMass_cons, chainMass_cons, chainMass_cons]
  have := consistencyLength_defect_ge_two h1 h2 h3 hc
  omega

/-! ## The power ladder -/

/-- The aligned checkpoint ladder: `len + 1` consecutive powers of
two starting at `2 ^ q`. -/
def ladder (q len : ℕ) : List ℕ :=
  (List.range (len + 1)).map fun i => 2 ^ (q + i)

theorem ladder_chain : ∀ len q m p, m < 2 ^ q → 2 ^ (q + len) < p →
    List.IsChain (· < ·) (m :: ladder q len ++ [p]) := by
  intro len
  induction len with
  | zero =>
    intro q m p hlo hhi
    have hhi' : 2 ^ q < p := by simpa using hhi
    simp only [ladder, List.cons_append]
    exact List.isChain_cons_cons.mpr ⟨hlo,
      List.isChain_cons_cons.mpr ⟨hhi', List.isChain_singleton p⟩⟩
  | succ len ih =>
    intro q m p hlo hhi
    have hexp : ladder q (len + 1) = 2 ^ q :: ladder (q + 1) len := by
      unfold ladder
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ List.cons (by simp) ?_
      apply List.map_congr_left
      intro i _
      show 2 ^ (q + (i + 1)) = 2 ^ (q + 1 + i)
      congr 1
      omega
    rw [hexp, List.cons_append]
    refine List.isChain_cons_cons.mpr ⟨hlo, ?_⟩
    exact ih (q + 1) (2 ^ q) p (by rw [pow_succ]; omega)
      (by rw [(by omega : q + 1 + len = q + (len + 1))]; exact hhi)

/-- The power ladder is a free schedule: its persisted mass is
exactly the direct proof length, at every budget the window's powers
allow. -/
theorem chainMass_ladder {m p q len : ℕ} (h1 : 1 ≤ m) (hlo : m < 2 ^ q)
    (hhi : 2 ^ (q + len) < p) :
    chainMass (m :: ladder q len ++ [p]) = consistencyLength m p := by
  refine (chainMass_eq_direct_iff_pow2 m p (ladder q len) h1
    (ladder_chain len q m p hlo hhi)).mpr ?_
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact pow2_two_pow _

end MinervaOrder.HistoryTree

/-! The schedule layer adds no axioms beyond the Mathlib baseline. -/

/-- info: 'MinervaOrder.HistoryTree.zeroCount_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.zeroCount_zero

/-- info: 'MinervaOrder.HistoryTree.zeroCount_succ' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.zeroCount_succ

/-- info: 'MinervaOrder.HistoryTree.mod_two_pow_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.mod_two_pow_succ

/-- info: 'MinervaOrder.HistoryTree.zeroCount_popCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.zeroCount_popCount

/-- info: 'MinervaOrder.HistoryTree.zeroCount_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.zeroCount_mono

/-- info: 'MinervaOrder.HistoryTree.zeroCount_trailingOnes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.zeroCount_trailingOnes

/-- info: 'MinervaOrder.HistoryTree.zeroCount_trailingOnes_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.zeroCount_trailingOnes_succ

/-- info: 'MinervaOrder.HistoryTree.zeroCount_eq_zero_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.zeroCount_eq_zero_iff

/-- info: 'MinervaOrder.HistoryTree.diffLen_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.diffLen_pos

/-- info: 'MinervaOrder.HistoryTree.diffLen_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.diffLen_trichotomy

/-- info: 'MinervaOrder.HistoryTree.diffLen_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.diffLen_agree

/-- info: 'MinervaOrder.HistoryTree.diffLen_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.diffLen_le_iff

/-- info: 'MinervaOrder.HistoryTree.succ_trailingOnes_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.succ_trailingOnes_factorization

/-- info: 'MinervaOrder.HistoryTree.diffLen_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.diffLen_antitone

/-- info: 'MinervaOrder.HistoryTree.diffLen_pred_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.diffLen_pred_succ

/-- info: 'MinervaOrder.HistoryTree.popCount_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.popCount_split

/-- info: 'MinervaOrder.HistoryTree.popCount_trailingOnes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.popCount_trailingOnes

/-- info: 'MinervaOrder.HistoryTree.consistencyLength_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.consistencyLength_offset

/-- info: 'MinervaOrder.HistoryTree.consistencyLength_succ_pred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.consistencyLength_succ_pred

/-- info: 'MinervaOrder.HistoryTree.consistencyLength_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.consistencyLength_concat

/-- info: 'MinervaOrder.HistoryTree.consistencyLength_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.consistencyLength_step

/-- info: 'MinervaOrder.HistoryTree.consistencyLength_monge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.consistencyLength_monge

/-- info: 'MinervaOrder.HistoryTree.consistencyLength_defect_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.consistencyLength_defect_antitone

/-- info: 'MinervaOrder.HistoryTree.fenwickStep_def' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.fenwickStep_def

/-- info: 'MinervaOrder.HistoryTree.lt_fenwickStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.lt_fenwickStep

/-- info: 'MinervaOrder.HistoryTree.trailingZeros_two_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.trailingZeros_two_pow_mul

/-- info: 'MinervaOrder.HistoryTree.trailingZeros_fenwickStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.trailingZeros_fenwickStep

/-- info: 'MinervaOrder.HistoryTree.Climbs.lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.Climbs.lt

/-- info: 'MinervaOrder.HistoryTree.Climbs.fenwickStep_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.Climbs.fenwickStep_le

/-- info: 'MinervaOrder.HistoryTree.Climbs.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.Climbs.block

/-- info: 'MinervaOrder.HistoryTree.Climbs.extend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.Climbs.extend

/-- info: 'MinervaOrder.HistoryTree.Climbs.split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.Climbs.split

/-- info: 'MinervaOrder.HistoryTree.climbs_of_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.climbs_of_block

/-- info: 'MinervaOrder.HistoryTree.climbs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.climbs_iff

/-- info: 'MinervaOrder.HistoryTree.fenwickStep_factorization' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.fenwickStep_factorization

/-- info: 'MinervaOrder.HistoryTree.fenwickStep_preserves_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.fenwickStep_preserves_block

/-- info: 'MinervaOrder.HistoryTree.climbCount_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.climbCount_stop

/-- info: 'MinervaOrder.HistoryTree.climbCount_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.climbCount_go

/-- info: 'MinervaOrder.HistoryTree.climbCount_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.climbCount_succ

/-- info: 'MinervaOrder.HistoryTree.consistencyLength_climbCount_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.consistencyLength_climbCount_step

/-- info: 'MinervaOrder.HistoryTree.consistencyLength_fenwick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.consistencyLength_fenwick

/-- info: 'MinervaOrder.HistoryTree.trailingZeros_double' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.trailingZeros_double

/-- info: 'MinervaOrder.HistoryTree.pow2_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.pow2_double

/-- info: 'MinervaOrder.HistoryTree.fenwickStep_double' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.fenwickStep_double

/-- info: 'MinervaOrder.HistoryTree.climbCount_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.climbCount_double

/-- info: 'MinervaOrder.HistoryTree.consistencyLength_succ_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.consistencyLength_succ_double

/-- info: 'MinervaOrder.HistoryTree.consistencyLength_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.consistencyLength_double

/-- info: 'MinervaOrder.HistoryTree.consistencyLength_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.consistencyLength_scale

/-- info: 'MinervaOrder.HistoryTree.chainMass_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.chainMass_exact

/-- info: 'MinervaOrder.HistoryTree.chainMass_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.chainMass_singleton

/-- info: 'MinervaOrder.HistoryTree.chainMass_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.chainMass_append

/-- info: 'MinervaOrder.HistoryTree.chainMass_insert_pow2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.chainMass_insert_pow2

/-- info: 'MinervaOrder.HistoryTree.chainMass_remove_not_pow2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.chainMass_remove_not_pow2

/-- info: 'MinervaOrder.HistoryTree.ladder_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.ladder_chain

/-- info: 'MinervaOrder.HistoryTree.chainMass_ladder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.chainMass_ladder
