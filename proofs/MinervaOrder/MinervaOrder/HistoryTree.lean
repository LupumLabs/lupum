/-
The RFC 9162 history-tree consistency model (S630, ruling R-183).

Layer-1 model for Titania's RFC 9162 profile: the
recursive Merkle head, the recursive SUBPROOF generator, and the
iterative fn/sn consistency verifier, each mirrored over unbounded
natural numbers and lists with the node hash abstract. The two proof
algorithms are defined independently, exactly as the RFC and the
shipped code define them. Their connection is a theorem in
`HistoryTreeEquivalence`, not a definition.

The model exposes two hash-free shape functions. `subproofShape` is
the generator's recursion over bare leaf intervals. `walkShape` is the
verifier's index walk over bare leaf intervals. Every proof element
either algorithm touches is the head of one canonical interval, and
the walk-shape equivalence theorem identifies the two interval lists.

Machine-width facts are out of scope: the shipped code walks 64-bit
registers, this model walks ℕ, and the agreement of the two on the
reachable domain is a separately graded correspondence boundary
(rulings R-133 and R-112). A logical right shift is division by a
power of two throughout. The theorems here are definitional equations
and bit lemmas; the equivalence and completeness modules spend them.
-/
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring.RingNF

namespace MinervaOrder

namespace HistoryTree

/-! ## Binary arithmetic

The verifier's control flow is arithmetic on `m - 1` and `n - 1`:
trailing-one stripping, parity, equality, and trailing-zero
realignment. The lemmas here are the complete substrate the shape
theorems spend. -/

/-- The largest power of two strictly below `size`, for `2 ≤ size`.
Mirrors `1 << (count - 1).ilog2()` in the shipped `split_point`. -/
def splitCount (size : ℕ) : ℕ := 2 ^ Nat.log 2 (size - 1)

theorem splitCount_pos (size : ℕ) : 0 < splitCount size := by
  unfold splitCount
  positivity

theorem splitCount_lt {size : ℕ} (h : 2 ≤ size) : splitCount size < size := by
  have hle := Nat.pow_log_le_self 2 (x := size - 1) (by omega)
  unfold splitCount
  omega

theorem le_two_mul_splitCount {size : ℕ} (h : 2 ≤ size) :
    size ≤ 2 * splitCount size := by
  have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (size - 1)
  have hp : (2 : ℕ) ^ (Nat.log 2 (size - 1) + 1) = 2 * 2 ^ Nat.log 2 (size - 1) := by
    rw [pow_succ]; ring
  unfold splitCount
  omega

/-- The split is determined by any bracketing pair of powers. -/
theorem splitCount_eq {size ℓ : ℕ} (h1 : 2 ^ ℓ < size) (h2 : size ≤ 2 ^ (ℓ + 1)) :
    splitCount size = 2 ^ ℓ := by
  unfold splitCount
  congr 1
  exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)

/-- The number of trailing one bits. Mirrors `trailing_ones` on the
values the shipped verifier reaches. -/
def trailingOnes (x : ℕ) : ℕ :=
  if x % 2 = 1 then trailingOnes (x / 2) + 1 else 0
termination_by x
decreasing_by omega

theorem trailingOnes_even {x : ℕ} (h : x % 2 = 0) : trailingOnes x = 0 := by
  rw [trailingOnes, if_neg (by omega)]

theorem trailingOnes_odd {x : ℕ} (h : x % 2 = 1) :
    trailingOnes x = trailingOnes (x / 2) + 1 := by
  rw [trailingOnes, if_pos h]

/-- Stripping the trailing ones factors the successor:
`x + 1 = 2 ^ t * (x / 2 ^ t + 1)`. -/
theorem trailingOnes_decompose (x : ℕ) :
    x + 1 = 2 ^ trailingOnes x * (x / 2 ^ trailingOnes x + 1) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · rw [trailingOnes_even he]; simp
    · rw [trailingOnes_odd ho]
      have hrec := ih (x / 2) (by omega)
      have hpow : (2 : ℕ) ^ (trailingOnes (x / 2) + 1) = 2 * 2 ^ trailingOnes (x / 2) := by
        rw [pow_succ]; ring
      have hdiv : x / 2 / 2 ^ trailingOnes (x / 2) = x / (2 * 2 ^ trailingOnes (x / 2)) := by
        rw [Nat.div_div_eq_div_mul]
      rw [hdiv] at hrec
      have hx : x + 1 = 2 * (x / 2 + 1) := by omega
      rw [hpow, hx, hrec]
      ring

/-- The bit above the trailing ones is clear. -/
theorem shiftRight_trailingOnes_even (x : ℕ) : x / 2 ^ trailingOnes x % 2 = 0 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · rw [trailingOnes_even he]; simpa using he
    · rw [trailingOnes_odd ho]
      have hrec := ih (x / 2) (by omega)
      have hpow : (2 : ℕ) ^ (trailingOnes (x / 2) + 1) = 2 * 2 ^ trailingOnes (x / 2) := by
        rw [pow_succ]; ring
      rw [hpow]
      rwa [Nat.div_div_eq_div_mul] at hrec

theorem two_pow_trailingOnes_le (x : ℕ) : 2 ^ trailingOnes x ≤ x + 1 := by
  have h := trailingOnes_decompose x
  have h2 : 2 ^ trailingOnes x ≤ 2 ^ trailingOnes x * (x / 2 ^ trailingOnes x + 1) := by
    conv_lhs => rw [← mul_one (2 ^ trailingOnes x)]
    exact Nat.mul_le_mul (le_refl _) (Nat.le_add_left 1 _)
  omega

theorem trailingOnes_pred_pow (q : ℕ) : trailingOnes (2 ^ q - 1) = q := by
  induction q with
  | zero => simpa using trailingOnes_even (x := 0) rfl
  | succ q ih =>
    have hp : (2 : ℕ) ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ]; ring
    have hq : (0 : ℕ) < 2 ^ q := by positivity
    have hodd : (2 ^ (q + 1) - 1) % 2 = 1 := by omega
    rw [trailingOnes_odd hodd]
    have hhalf : (2 ^ (q + 1) - 1) / 2 = 2 ^ q - 1 := by omega
    rw [hhalf, ih]

/-- A set top bit above the whole value leaves the trailing ones
unchanged, provided the low part is not all ones. -/
theorem trailingOnes_pow_add {q x : ℕ} (h : x + 1 < 2 ^ q) :
    trailingOnes (2 ^ q + x) = trailingOnes x := by
  induction q generalizing x with
  | zero => omega
  | succ q ih =>
    have hp : (2 : ℕ) ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ]; ring
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · have : (2 ^ (q + 1) + x) % 2 = 0 := by omega
      rw [trailingOnes_even this, trailingOnes_even he]
    · have hodd : (2 ^ (q + 1) + x) % 2 = 1 := by omega
      rw [trailingOnes_odd hodd, trailingOnes_odd ho]
      have hhalf : (2 ^ (q + 1) + x) / 2 = 2 ^ q + x / 2 := by omega
      rw [hhalf, ih (by omega)]

/-- The number of trailing zero bits, zero at zero. The shipped
verifier only reaches nonzero arguments. -/
def trailingZeros (x : ℕ) : ℕ :=
  if h : x = 0 then 0
  else if x % 2 = 0 then trailingZeros (x / 2) + 1 else 0
termination_by x
decreasing_by omega

theorem trailingZeros_odd {x : ℕ} (h : x % 2 = 1) : trailingZeros x = 0 := by
  rw [trailingZeros, dif_neg (by omega), if_neg (by omega)]

theorem trailingZeros_even {x : ℕ} (h0 : x ≠ 0) (h : x % 2 = 0) :
    trailingZeros x = trailingZeros (x / 2) + 1 := by
  rw [trailingZeros, dif_neg h0, if_pos h]

/-- Stripping the trailing zeros factors the value exactly. -/
theorem trailingZeros_decompose {x : ℕ} (h : x ≠ 0) :
    x = 2 ^ trailingZeros x * (x / 2 ^ trailingZeros x) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · rw [trailingZeros_even h he]
      have hrec := ih (x / 2) (by omega) (by omega)
      have hpow : (2 : ℕ) ^ (trailingZeros (x / 2) + 1) = 2 * 2 ^ trailingZeros (x / 2) := by
        rw [pow_succ]; ring
      have hdiv : x / 2 / 2 ^ trailingZeros (x / 2) = x / (2 * 2 ^ trailingZeros (x / 2)) := by
        rw [Nat.div_div_eq_div_mul]
      rw [hdiv] at hrec
      have hx : x = 2 * (x / 2) := by omega
      rw [hpow]
      calc x = 2 * (x / 2) := hx
        _ = 2 * (2 ^ trailingZeros (x / 2) * (x / (2 * 2 ^ trailingZeros (x / 2)))) := by
            rw [← hrec]
        _ = 2 * 2 ^ trailingZeros (x / 2) * (x / (2 * 2 ^ trailingZeros (x / 2))) := by
            ring
    · rw [trailingZeros_odd ho]; simp

/-- The bit above the trailing zeros is set. -/
theorem shiftRight_trailingZeros_odd {x : ℕ} (h : x ≠ 0) :
    x / 2 ^ trailingZeros x % 2 = 1 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · rw [trailingZeros_even h he]
      have hrec := ih (x / 2) (by omega) (by omega)
      have hpow : (2 : ℕ) ^ (trailingZeros (x / 2) + 1) = 2 * 2 ^ trailingZeros (x / 2) := by
        rw [pow_succ]; ring
      rw [hpow]
      rwa [Nat.div_div_eq_div_mul] at hrec
    · rw [trailingZeros_odd ho]; simpa using ho

/-- Removing the trailing zeros and their closing one strictly decreases a
nonzero index. -/
theorem shiftRight_trailingZeros_succ_lt {x : ℕ} (h : x ≠ 0) :
    x / 2 ^ (trailingZeros x + 1) < x := by
  have hpow : (2 : ℕ) ^ (trailingZeros x + 1) =
      2 * 2 ^ trailingZeros x := by
    rw [pow_succ]
    ring
  have hpos : (0 : ℕ) < 2 ^ trailingZeros x := by positivity
  exact Nat.div_lt_self (by omega) (by omega)

theorem two_pow_trailingZeros_le {x : ℕ} (h : x ≠ 0) : 2 ^ trailingZeros x ≤ x := by
  have hd := trailingZeros_decompose h
  have hq : x / 2 ^ trailingZeros x ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hd
    exact h hd
  have h2 : 2 ^ trailingZeros x ≤ 2 ^ trailingZeros x * (x / 2 ^ trailingZeros x) := by
    conv_lhs => rw [← mul_one (2 ^ trailingZeros x)]
    exact Nat.mul_le_mul (le_refl _) (Nat.one_le_iff_ne_zero.mpr hq)
  omega

theorem trailingZeros_two_pow (k : ℕ) : trailingZeros (2 ^ k) = k := by
  induction k with
  | zero => simpa using trailingZeros_odd (x := 1) rfl
  | succ k ih =>
    have hp : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hq : (0 : ℕ) < 2 ^ k := by positivity
    rw [trailingZeros_even (by omega) (by omega)]
    have hhalf : 2 ^ (k + 1) / 2 = 2 ^ k := by omega
    rw [hhalf, ih]

/-- A set top bit above a nonzero value leaves the trailing zeros
unchanged. -/
theorem trailingZeros_pow_add {k x : ℕ} (h0 : x ≠ 0) (h : x < 2 ^ k) :
    trailingZeros (2 ^ k + x) = trailingZeros x := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    have hp : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · have heven : (2 ^ (k + 1) + x) % 2 = 0 := by omega
      rw [trailingZeros_even (by omega) heven, trailingZeros_even h0 he]
      have hhalf : (2 ^ (k + 1) + x) / 2 = 2 ^ k + x / 2 := by omega
      rw [hhalf, ih (by omega) (by omega)]
    · have hodd : (2 ^ (k + 1) + x) % 2 = 1 := by omega
      rw [trailingZeros_odd hodd, trailingZeros_odd ho]

/-- Shifts compose: two divisions by powers are one division. -/
theorem div_pow_div (x a b : ℕ) : x / 2 ^ a / 2 ^ b = x / 2 ^ (a + b) := by
  rw [Nat.div_div_eq_div_mul, pow_add]

theorem div_pow_div_two (x a : ℕ) : x / 2 ^ a / 2 = x / 2 ^ (a + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

/-- A shift distributes over a set top bit. -/
theorem pow_add_div {q ℓ : ℕ} (x : ℕ) (h : ℓ ≤ q) :
    (2 ^ q + x) / 2 ^ ℓ = 2 ^ (q - ℓ) + x / 2 ^ ℓ := by
  have hsplit : (2 : ℕ) ^ q = 2 ^ ℓ * 2 ^ (q - ℓ) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit, Nat.mul_add_div (by positivity)]

/-- A shifted all-ones word is the shorter all-ones word. -/
theorem pred_pow_div {q ℓ : ℕ} (h : ℓ ≤ q) : (2 ^ q - 1) / 2 ^ ℓ = 2 ^ (q - ℓ) - 1 := by
  have hsplit : (2 : ℕ) ^ q = 2 ^ ℓ * 2 ^ (q - ℓ) := by
    rw [← pow_add]; congr 1; omega
  have hℓ : (0 : ℕ) < 2 ^ ℓ := by positivity
  have hq : (0 : ℕ) < 2 ^ (q - ℓ) := by positivity
  obtain ⟨b, hb⟩ : ∃ b, 2 ^ (q - ℓ) = b + 1 := ⟨2 ^ (q - ℓ) - 1, by omega⟩
  rw [hb] at hsplit
  have hval : 2 ^ q - 1 = 2 ^ ℓ * b + (2 ^ ℓ - 1) := by
    have hexp : (2 : ℕ) ^ ℓ * (b + 1) = 2 ^ ℓ * b + 2 ^ ℓ := by ring
    omega
  rw [hval, Nat.mul_add_div hℓ, Nat.div_eq_of_lt (by omega)]
  omega

/-! ## Powers of two -/

/-- Power-of-two detection. Mirrors `is_power_of_two`; zero is not a
power of two. -/
def pow2 (m : ℕ) : Prop := m = 2 ^ Nat.log 2 m

instance : DecidablePred pow2 := fun m => inferInstanceAs (Decidable (m = _))

theorem pow2_two_pow (q : ℕ) : pow2 (2 ^ q) := by
  unfold pow2
  rw [Nat.log_pow (by omega)]

theorem pow2_def {m : ℕ} : pow2 m ↔ ∃ q, m = 2 ^ q :=
  ⟨fun h => ⟨_, h⟩, fun ⟨q, hq⟩ => hq ▸ pow2_two_pow q⟩

theorem not_pow2_of_between {q m : ℕ} (h1 : 2 ^ q < m) (h2 : m < 2 ^ (q + 1)) :
    ¬pow2 m := by
  rw [pow2_def]
  rintro ⟨r, rfl⟩
  have hlog : Nat.log 2 (2 ^ r) = q :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
  rw [Nat.log_pow (by omega)] at hlog
  subst hlog
  omega

/-- For positive `m`, being a power of two is exactly the vanishing of
the stripped index `(m - 1) / 2 ^ trailingOnes (m - 1)`. -/
theorem pow2_iff_stripped_eq_zero {m : ℕ} (h : 1 ≤ m) :
    pow2 m ↔ (m - 1) / 2 ^ trailingOnes (m - 1) = 0 := by
  have hd := trailingOnes_decompose (m - 1)
  have heven := shiftRight_trailingOnes_even (m - 1)
  set t := trailingOnes (m - 1) with htdef
  set f := (m - 1) / 2 ^ t with hfdef
  constructor
  · intro hp
    rw [pow2_def] at hp
    obtain ⟨q, hq⟩ := hp
    by_contra hf
    have hdvd : (f + 1) ∣ 2 ^ q := by
      refine ⟨2 ^ t, ?_⟩
      have hcomm : (f + 1) * 2 ^ t = 2 ^ t * (f + 1) := by ring
      rw [← hq, hcomm]
      omega
    have hodd : Odd (f + 1) := by
      rcases Nat.even_or_odd (f + 1) with he | ho
      · exfalso
        rw [Nat.even_iff] at he
        omega
      · exact ho
    have hcop : Nat.Coprime (2 ^ q) (f + 1) :=
      Nat.Coprime.pow_left q (Nat.coprime_two_left.mpr hodd)
    have hone : f + 1 = 1 := Nat.eq_one_of_dvd_coprimes hcop hdvd dvd_rfl
    omega
  · intro hf
    rw [hf] at hd
    have hm : m = 2 ^ t := by omega
    exact hm ▸ pow2_two_pow _

/-! ## The Merkle head and the SUBPROOF generator -/

variable {α : Type*} (ε : α) (node : α → α → α)

/-- The Merkle tree head of a digest sequence. The empty head is the
opaque `ε`; a singleton is its own head; a longer sequence splits at
the largest power of two below its length. Mirrors `head`. -/
def head (l : List α) : α :=
  if _ : l.length ≤ 1 then l.headD ε
  else
    node (head (l.take (splitCount l.length))) (head (l.drop (splitCount l.length)))
termination_by l.length
decreasing_by
  · have h1 := splitCount_lt (size := l.length) (by omega)
    simp only [List.length_take]
    omega
  · have h2 := splitCount_pos l.length
    simp only [List.length_drop]
    omega

theorem head_le_one {l : List α} (h : l.length ≤ 1) : head ε node l = l.headD ε := by
  rw [head, dif_pos h]

theorem head_split {l : List α} (h : 2 ≤ l.length) :
    head ε node l =
      node (head ε node (l.take (splitCount l.length)))
        (head ε node (l.drop (splitCount l.length))) := by
  rw [head, dif_neg (by omega)]

/-- The strict consistency proof `SUBPROOF(m, l, whole)`, RFC 9162
Section 2.1.4.1. Mirrors `subproof`: outside the shipped assertion
domain `1 ≤ m ≤ l.length` the base clause additionally absorbs the
degenerate sizes, which the shipped code rejects before recursing. -/
def subproof (l : List α) (m : ℕ) (whole : Bool) : List α :=
  if _ : l.length ≤ m ∨ l.length ≤ 1 then if whole then [] else [head ε node l]
  else
    if m ≤ splitCount l.length then
      subproof (l.take (splitCount l.length)) m whole ++
        [head ε node (l.drop (splitCount l.length))]
    else
      subproof (l.drop (splitCount l.length)) (m - splitCount l.length) false ++
        [head ε node (l.take (splitCount l.length))]
termination_by l.length
decreasing_by
  · have h1 := splitCount_lt (size := l.length) (by omega)
    simp only [List.length_take]
    omega
  · have h2 := splitCount_pos l.length
    simp only [List.length_drop]
    omega

theorem subproof_base {l : List α} {m : ℕ} {whole : Bool}
    (h : l.length ≤ m ∨ l.length ≤ 1) :
    subproof ε node l m whole = if whole then [] else [head ε node l] := by
  rw [subproof, dif_pos h]

theorem subproof_left {l : List α} {m : ℕ} {whole : Bool}
    (h1 : ¬(l.length ≤ m ∨ l.length ≤ 1)) (h2 : m ≤ splitCount l.length) :
    subproof ε node l m whole =
      subproof ε node (l.take (splitCount l.length)) m whole ++
        [head ε node (l.drop (splitCount l.length))] := by
  rw [subproof, dif_neg h1, if_pos h2]

theorem subproof_right {l : List α} {m : ℕ} {whole : Bool}
    (h1 : ¬(l.length ≤ m ∨ l.length ≤ 1)) (h2 : ¬m ≤ splitCount l.length) :
    subproof ε node l m whole =
      subproof ε node (l.drop (splitCount l.length)) (m - splitCount l.length) false ++
        [head ε node (l.take (splitCount l.length))] := by
  rw [subproof, dif_neg h1, if_neg h2]

/-! ## Leaf intervals -/

/-- The half-open leaf interval `[a, b)` of a digest sequence. -/
def segment (l : List α) (a b : ℕ) : List α := (l.drop a).take (b - a)

theorem segment_zero (l : List α) (b : ℕ) : segment l 0 b = l.take b := by
  simp [segment]

theorem segment_all (l : List α) : segment l 0 l.length = l := by
  simp [segment]

theorem segment_length {l : List α} {a b : ℕ} (h2 : b ≤ l.length) :
    (segment l a b).length = b - a := by
  simp only [segment, List.length_take, List.length_drop]
  omega

theorem segment_append {l : List α} {a c b : ℕ} (h1 : a ≤ c) (h2 : c ≤ b) :
    segment l a b = segment l a c ++ segment l c b := by
  unfold segment
  have hsum : b - a = (c - a) + (b - c) := by omega
  rw [hsum, List.take_add, List.drop_drop]
  congr 3
  omega

theorem segment_take {l : List α} {n a b : ℕ} (h : b ≤ n) :
    segment (l.take n) a b = segment l a b := by
  unfold segment
  rw [List.drop_take, List.take_take]
  congr 1
  omega

/-- The canonical split of an interval whose length lies in
`(2 ^ ℓ, 2 ^ (ℓ + 1)]` is at `a + 2 ^ ℓ`. -/
theorem head_segment_split {l : List α} {a b ℓ : ℕ} (hb : b ≤ l.length)
    (h1 : 2 ^ ℓ < b - a) (h2 : b - a ≤ 2 ^ (ℓ + 1)) :
    head ε node (segment l a b) =
      node (head ε node (segment l a (a + 2 ^ ℓ)))
        (head ε node (segment l (a + 2 ^ ℓ) b)) := by
  have hpow : (0 : ℕ) < 2 ^ ℓ := by positivity
  have hlen : (segment l a b).length = b - a := segment_length hb
  rw [head_split ε node (l := segment l a b) (by omega)]
  rw [hlen, splitCount_eq h1 h2]
  congr 1
  · unfold segment
    rw [List.take_take]
    have harg : min (2 ^ ℓ) (b - a) = a + 2 ^ ℓ - a := by omega
    rw [harg]
  · unfold segment
    rw [List.drop_take, List.drop_drop]
    have harg : b - a - 2 ^ ℓ = b - (a + 2 ^ ℓ) := by omega
    rw [harg]

/-! ## The two shapes

Both algorithms touch proof elements that are heads of canonical leaf
intervals. The shapes record only the intervals. -/

/-- The generator's shape: the leaf intervals `SUBPROOF` emits, in
emission order, over the global interval `[lo, hi)` with global prefix
boundary `m`. The guard mirrors `subproof` under `segment`. -/
def subproofShape (lo hi m : ℕ) (whole : Bool) : List (ℕ × ℕ) :=
  if _ : hi ≤ m ∨ hi - lo ≤ 1 then if whole then [] else [(lo, hi)]
  else
    if m ≤ lo + splitCount (hi - lo) then
      subproofShape lo (lo + splitCount (hi - lo)) m whole ++
        [(lo + splitCount (hi - lo), hi)]
    else
      subproofShape (lo + splitCount (hi - lo)) hi m false ++
        [(lo, lo + splitCount (hi - lo))]
termination_by hi - lo
decreasing_by
  · have h1 := splitCount_lt (size := hi - lo) (by omega)
    omega
  · have h2 := splitCount_pos (hi - lo)
    omega

theorem subproofShape_base {lo hi m : ℕ} {whole : Bool}
    (h : hi ≤ m ∨ hi - lo ≤ 1) :
    subproofShape lo hi m whole = if whole then [] else [(lo, hi)] := by
  rw [subproofShape, dif_pos h]

theorem subproofShape_left {lo hi m : ℕ} {whole : Bool}
    (h1 : ¬(hi ≤ m ∨ hi - lo ≤ 1)) (h2 : m ≤ lo + splitCount (hi - lo)) :
    subproofShape lo hi m whole =
      subproofShape lo (lo + splitCount (hi - lo)) m whole ++
        [(lo + splitCount (hi - lo), hi)] := by
  rw [subproofShape, dif_neg h1, if_pos h2]

theorem subproofShape_right {lo hi m : ℕ} {whole : Bool}
    (h1 : ¬(hi ≤ m ∨ hi - lo ≤ 1)) (h2 : ¬m ≤ lo + splitCount (hi - lo)) :
    subproofShape lo hi m whole =
      subproofShape (lo + splitCount (hi - lo)) hi m false ++
        [(lo, lo + splitCount (hi - lo))] := by
  rw [subproofShape, dif_neg h1, if_neg h2]

/-- The verifier's shape: the sibling intervals the fn/sn walk
demands, in consumption order, from state `(f, s)` at tree level `ℓ`
in the tree of `n` leaves. The three arms mirror the shipped loop:
odd index takes a complete left sibling, an even index equal to the
total index takes the left sibling closing its zero run and realigns,
any other index takes a right-truncated right sibling. -/
def walkShape (n ℓ f s : ℕ) : List (ℕ × ℕ) :=
  if _ : s = 0 then []
  else if f % 2 = 1 then
    ((f - 1) * 2 ^ ℓ, f * 2 ^ ℓ) :: walkShape n (ℓ + 1) (f / 2) (s / 2)
  else if f = s then
    ((f - 2 ^ trailingZeros f) * 2 ^ ℓ, f * 2 ^ ℓ) ::
      walkShape n (ℓ + trailingZeros f + 1) (f / 2 ^ (trailingZeros f + 1))
        (s / 2 ^ (trailingZeros f + 1))
  else
    ((f + 1) * 2 ^ ℓ, min ((f + 2) * 2 ^ ℓ) n) ::
      walkShape n (ℓ + 1) (f / 2) (s / 2)
termination_by s
decreasing_by
  · omega
  · subst f
    exact shiftRight_trailingZeros_succ_lt (by omega)
  · omega

theorem walkShape_zero {n ℓ f : ℕ} : walkShape n ℓ f 0 = [] := by
  rw [walkShape, dif_pos rfl]

theorem walkShape_odd {n ℓ f s : ℕ} (hs : s ≠ 0) (hf : f % 2 = 1) :
    walkShape n ℓ f s =
      ((f - 1) * 2 ^ ℓ, f * 2 ^ ℓ) :: walkShape n (ℓ + 1) (f / 2) (s / 2) := by
  rw [walkShape, dif_neg hs, if_pos hf]

theorem walkShape_even_eq {n ℓ f s : ℕ} (hs : s ≠ 0) (hf : f % 2 = 0) (hfs : f = s) :
    walkShape n ℓ f s =
      ((f - 2 ^ trailingZeros f) * 2 ^ ℓ, f * 2 ^ ℓ) ::
        walkShape n (ℓ + trailingZeros f + 1) (f / 2 ^ (trailingZeros f + 1))
          (s / 2 ^ (trailingZeros f + 1)) := by
  rw [walkShape, dif_neg hs, if_neg (by omega), if_pos hfs]

theorem walkShape_right {n ℓ f s : ℕ} (hs : s ≠ 0) (hf : f % 2 = 0) (hfs : f ≠ s) :
    walkShape n ℓ f s =
      ((f + 1) * 2 ^ ℓ, min ((f + 2) * 2 ^ ℓ) n) ::
        walkShape n (ℓ + 1) (f / 2) (s / 2) := by
  rw [walkShape, dif_neg hs, if_neg (by omega), if_neg hfs]

/-- The verifier shape with its seed interval. With `whole` set, a
power-of-two prefix supplies its seed from the claimed earlier head
and ships no seed element; every other case ships the seed as the
first proof element. -/
def verifierShape (m n : ℕ) (whole : Bool) : List (ℕ × ℕ) :=
  (if whole ∧ pow2 m then []
   else [((m - 1) / 2 ^ trailingOnes (m - 1) * 2 ^ trailingOnes (m - 1), m)]) ++
    walkShape n (trailingOnes (m - 1)) ((m - 1) / 2 ^ trailingOnes (m - 1))
      ((n - 1) / 2 ^ trailingOnes (m - 1))

/-! ## The iterative verifier -/

/-- One pass of the shipped verifier loop over the remaining proof
path. The accumulator pair climbs both trees; the index pair drives
every branch; refusal is `none`. Mirrors the `for sibling in path`
loop, including the guard on an exhausted total index. -/
def runWalk : α × α → ℕ → ℕ → List α → Option (α × α × ℕ × ℕ)
  | (fe, fl), f, s, [] => some (fe, fl, f, s)
  | (fe, fl), f, s, sib :: rest =>
    if s = 0 then none
    else if f % 2 = 1 ∨ f = s then
      if f % 2 = 0 then
        runWalk (node sib fe, node sib fl) (f / 2 ^ trailingZeros f / 2)
          (s / 2 ^ trailingZeros f / 2) rest
      else runWalk (node sib fe, node sib fl) (f / 2) (s / 2) rest
    else runWalk (fe, node fl sib) (f / 2) (s / 2) rest

/-- Loop acceptance: the walk consumes the whole path, exhausts the
total counter, and lands both accumulators on the claimed heads.
`runWalk` is deterministic, so the existential is exact. -/
def walkAccept (m n : ℕ) (earlier later seed : α) (path : List α) : Prop :=
  ∃ climbedEarlier climbedLater final,
    runWalk node (seed, seed) ((m - 1) / 2 ^ trailingOnes (m - 1))
      ((n - 1) / 2 ^ trailingOnes (m - 1)) path =
      some (climbedEarlier, climbedLater, final, 0) ∧
    climbedEarlier = earlier ∧ climbedLater = later

/-- The shipped `verify_consistency`, RFC 9162 Section 2.1.4.2 plus
the house boundary policy: zero or overshooting prefixes refuse, the
equal case demands an empty proof and equal heads, and otherwise the
seed comes from the claimed earlier head exactly when the prefix count
is a power of two. -/
def verify (m n : ℕ) (earlier later : α) (proof : List α) : Prop :=
  if m = 0 ∨ n < m then False
  else if m = n then proof = [] ∧ earlier = later
  else if pow2 m then walkAccept node m n earlier later earlier proof
  else
    match proof with
    | [] => False
    | seed :: path => walkAccept node m n earlier later seed path

/-! ## The walk length -/

/-- The number of loop iterations the index walk forces. Control flow
depends only on the index pair, never on digests. -/
def walkLen (f s : ℕ) : ℕ :=
  if _ : s = 0 then 0
  else if f % 2 = 1 then walkLen (f / 2) (s / 2) + 1
  else if f = s then
    walkLen (f / 2 ^ (trailingZeros f + 1)) (s / 2 ^ (trailingZeros f + 1)) + 1
  else walkLen (f / 2) (s / 2) + 1
termination_by s
decreasing_by
  · omega
  · subst f
    exact shiftRight_trailingZeros_succ_lt (by omega)
  · omega

theorem walkLen_zero {f : ℕ} : walkLen f 0 = 0 := by
  rw [walkLen, dif_pos rfl]

theorem walkLen_odd {f s : ℕ} (hs : s ≠ 0) (hf : f % 2 = 1) :
    walkLen f s = walkLen (f / 2) (s / 2) + 1 := by
  rw [walkLen, dif_neg hs, if_pos hf]

theorem walkLen_even_eq {f s : ℕ} (hs : s ≠ 0) (hf : f % 2 = 0) (hfs : f = s) :
    walkLen f s =
      walkLen (f / 2 ^ (trailingZeros f + 1)) (s / 2 ^ (trailingZeros f + 1)) + 1 := by
  rw [walkLen, dif_neg hs, if_neg (by omega), if_pos hfs]

theorem walkLen_right {f s : ℕ} (hs : s ≠ 0) (hf : f % 2 = 0) (hfs : f ≠ s) :
    walkLen f s = walkLen (f / 2) (s / 2) + 1 := by
  rw [walkLen, dif_neg hs, if_neg (by omega), if_neg hfs]

/-- The exact proof length the verifier accepts for `m < n`, counting
the seed element exactly when the prefix is not a power of two. -/
def consistencyLength (m n : ℕ) : ℕ :=
  (if pow2 m then 0 else 1) +
    walkLen ((m - 1) / 2 ^ trailingOnes (m - 1)) ((n - 1) / 2 ^ trailingOnes (m - 1))

end HistoryTree

end MinervaOrder

/-! The arithmetic substrate adds no axioms beyond the Mathlib baseline. -/

/-- info: 'MinervaOrder.HistoryTree.splitCount_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.splitCount_pos

/-- info: 'MinervaOrder.HistoryTree.splitCount_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.splitCount_lt

/-- info: 'MinervaOrder.HistoryTree.le_two_mul_splitCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.le_two_mul_splitCount

/-- info: 'MinervaOrder.HistoryTree.splitCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.splitCount_eq

/-- info: 'MinervaOrder.HistoryTree.trailingOnes_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.trailingOnes_even

/-- info: 'MinervaOrder.HistoryTree.trailingOnes_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.trailingOnes_odd

/-- info: 'MinervaOrder.HistoryTree.trailingOnes_decompose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.trailingOnes_decompose

/-- info: 'MinervaOrder.HistoryTree.shiftRight_trailingOnes_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.shiftRight_trailingOnes_even

/-- info: 'MinervaOrder.HistoryTree.two_pow_trailingOnes_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.two_pow_trailingOnes_le

/-- info: 'MinervaOrder.HistoryTree.trailingOnes_pred_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.trailingOnes_pred_pow

/-- info: 'MinervaOrder.HistoryTree.trailingOnes_pow_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.trailingOnes_pow_add

/-- info: 'MinervaOrder.HistoryTree.trailingZeros_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.trailingZeros_odd

/-- info: 'MinervaOrder.HistoryTree.trailingZeros_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.trailingZeros_even

/-- info: 'MinervaOrder.HistoryTree.trailingZeros_decompose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.trailingZeros_decompose

/-- info: 'MinervaOrder.HistoryTree.shiftRight_trailingZeros_succ_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.shiftRight_trailingZeros_succ_lt

/-- info: 'MinervaOrder.HistoryTree.shiftRight_trailingZeros_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.shiftRight_trailingZeros_odd

/-- info: 'MinervaOrder.HistoryTree.two_pow_trailingZeros_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.two_pow_trailingZeros_le

/-- info: 'MinervaOrder.HistoryTree.trailingZeros_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.trailingZeros_two_pow

/-- info: 'MinervaOrder.HistoryTree.trailingZeros_pow_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.trailingZeros_pow_add

/-- info: 'MinervaOrder.HistoryTree.div_pow_div' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.div_pow_div

/-- info: 'MinervaOrder.HistoryTree.div_pow_div_two' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.div_pow_div_two

/-- info: 'MinervaOrder.HistoryTree.pow_add_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.pow_add_div

/-- info: 'MinervaOrder.HistoryTree.pred_pow_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.pred_pow_div

/-- info: 'MinervaOrder.HistoryTree.pow2_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.pow2_two_pow

/-- info: 'MinervaOrder.HistoryTree.pow2_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.pow2_def

/-- info: 'MinervaOrder.HistoryTree.not_pow2_of_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.not_pow2_of_between

/-- info: 'MinervaOrder.HistoryTree.pow2_iff_stripped_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.pow2_iff_stripped_eq_zero

/-- info: 'MinervaOrder.HistoryTree.head_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.head_le_one

/-- info: 'MinervaOrder.HistoryTree.head_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.head_split

/-- info: 'MinervaOrder.HistoryTree.subproof_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.subproof_base

/-- info: 'MinervaOrder.HistoryTree.subproof_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.subproof_left

/-- info: 'MinervaOrder.HistoryTree.subproof_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.subproof_right

/-- info: 'MinervaOrder.HistoryTree.segment_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.segment_zero

/-- info: 'MinervaOrder.HistoryTree.segment_all' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.segment_all

/-- info: 'MinervaOrder.HistoryTree.segment_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.segment_length

/-- info: 'MinervaOrder.HistoryTree.segment_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.segment_append

/-- info: 'MinervaOrder.HistoryTree.segment_take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.segment_take

/-- info: 'MinervaOrder.HistoryTree.head_segment_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.head_segment_split

/-- info: 'MinervaOrder.HistoryTree.subproofShape_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.subproofShape_base

/-- info: 'MinervaOrder.HistoryTree.subproofShape_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.subproofShape_left

/-- info: 'MinervaOrder.HistoryTree.subproofShape_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.subproofShape_right

/-- info: 'MinervaOrder.HistoryTree.walkShape_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkShape_zero

/-- info: 'MinervaOrder.HistoryTree.walkShape_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkShape_odd

/-- info: 'MinervaOrder.HistoryTree.walkShape_even_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkShape_even_eq

/-- info: 'MinervaOrder.HistoryTree.walkShape_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkShape_right

/-- info: 'MinervaOrder.HistoryTree.walkLen_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkLen_zero

/-- info: 'MinervaOrder.HistoryTree.walkLen_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkLen_odd

/-- info: 'MinervaOrder.HistoryTree.walkLen_even_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkLen_even_eq

/-- info: 'MinervaOrder.HistoryTree.walkLen_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkLen_right
