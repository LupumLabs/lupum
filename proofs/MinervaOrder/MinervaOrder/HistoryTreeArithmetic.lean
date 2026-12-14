/-
The exact length and work calculus of the history-tree verifier
(S640, ruling R-185).

 asked whether the exact arithmetic of RFC 9162 consistency
proofs lives in a decidable automata-theoretic fragment. The verdict
narrows the field: the numeric graphs of the proof length and the
verifier work are not synchronized, the compact arm stream has no
causal finite-state generator, and for the two owed formulas the
cheapest kernel route is the one the model already owns, the length
recursion and a loop invariant. This module lands both owed results
as theorems and leaves every automata frame gated until a consumer
arrives (ruling R-185).

`walkLen_closed` is the engine: over the stripped index pair the
loop count is the mismatch depth plus the population count of the
shared high suffix. `consistencyLength_closed` restates it for the
verifier's seeded length, and `consistencyLength_closed_xor` is the
report's offset spelling through `bitlen` and XOR. Proof-length and
work quantities are stated additively; predecessor coordinates still
use natural subtraction. `walkWork` prices the
verifier's node invocations: a left arm combines the sibling into
both accumulators, a right arm into one. `walkWork_eq` is the loop
invariant, the left-arm surplus is exactly the population count of
the stripped index, and `consistencyWork_closed` is the report's
work formula. `runWalk_costed` makes the count operational: the
cost functor over any node function replays an accepted run with
zero-cost siblings and returns its exact invocation total, so
`walkAccept_costed` prices the shipped loop itself, not a parallel
definition. `consistencyLength_succ` prices the adjacent step by
the odd part; it is the seed of every dense-schedule sum.

`popCount`, `bitlen`, and `diffLen` are opaque to `omega`; every
quotient and parity fact they need is proved once and consumed as
an opaque equation, the shield discipline of the completeness
module. No hash assumption, no machine-width claim, and no
Rust-source claim enters any statement (rulings R-112 and R-133).
-/
import MinervaOrder.HistoryTreeComposition

namespace MinervaOrder.HistoryTree

/-! ## The population count -/

/-- The number of set bits. The equations below are its complete
interface. -/
def popCount (x : ℕ) : ℕ :=
  if _ : x = 0 then 0 else popCount (x / 2) + x % 2
termination_by x
decreasing_by omega

theorem popCount_zero : popCount 0 = 0 := by
  rw [popCount, dif_pos rfl]

theorem popCount_pos {x : ℕ} (h : x ≠ 0) :
    popCount x = popCount (x / 2) + x % 2 := by
  rw [popCount, dif_neg h]

theorem popCount_even {x : ℕ} (h : x % 2 = 0) : popCount x = popCount (x / 2) := by
  by_cases h0 : x = 0
  · subst h0
    rw [Nat.zero_div]
  · rw [popCount_pos h0, h]
    omega

theorem popCount_odd {x : ℕ} (h : x % 2 = 1) :
    popCount x = popCount (x / 2) + 1 := by
  rw [popCount_pos (by omega), h]

/-- A carry across an even word sets exactly one new bit. -/
theorem popCount_succ_even {x : ℕ} (h : x % 2 = 0) :
    popCount (x + 1) = popCount x + 1 := by
  have h2 : (x + 1) / 2 = x / 2 := by omega
  rw [popCount_odd (by omega), h2, popCount_even h]

theorem popCount_two_pow_mul (t x : ℕ) : popCount (2 ^ t * x) = popCount x := by
  induction t with
  | zero => rw [pow_zero, one_mul]
  | succ t ih =>
    have hp : (2 : ℕ) ^ (t + 1) * x = 2 * (2 ^ t * x) := by rw [pow_succ]; ring
    have hh : 2 * (2 ^ t * x) / 2 = 2 ^ t * x := by omega
    rw [hp, popCount_even (by omega), hh, ih]

/-- Stripping the zero run and its closing one removes exactly one
set bit. -/
theorem popCount_realign {x : ℕ} (h : x ≠ 0) :
    popCount x = popCount (x / 2 ^ (trailingZeros x + 1)) + 1 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · have h2 : x / 2 ≠ 0 := by omega
      have hrec := ih (x / 2) (by omega) h2
      rw [popCount_even he, hrec, trailingZeros_even h he, div_two_div_pow]
    · have e1 : (2 : ℕ) ^ (0 + 1) = 2 := by norm_num
      rw [trailingZeros_odd ho, e1, popCount_odd ho]

/-! ## The mismatch depth -/

/-- The number of halvings until the two indices agree: the bit
length of their XOR, defined without bitwise machinery. -/
def diffLen (f s : ℕ) : ℕ :=
  if _ : f = s then 0 else diffLen (f / 2) (s / 2) + 1
termination_by f + s
decreasing_by omega

theorem diffLen_self (f : ℕ) : diffLen f f = 0 := by
  rw [diffLen, dif_pos rfl]

theorem diffLen_ne {f s : ℕ} (h : f ≠ s) :
    diffLen f s = diffLen (f / 2) (s / 2) + 1 := by
  rw [diffLen, dif_neg h]

/-- Below the trailing ones of the smaller index the two indices are
distinct, because those positions are maximal in the smaller index;
the mismatch depth therefore decomposes across the strip. -/
theorem diffLen_trailingOnes : ∀ x y, x < y →
    diffLen x y =
      trailingOnes x + diffLen (x / 2 ^ trailingOnes x) (y / 2 ^ trailingOnes x) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y h
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · rw [trailingOnes_even he, pow_zero, Nat.div_one, Nat.div_one, Nat.zero_add]
    · have hxy : x ≠ y := by omega
      have hhalf : x / 2 < y / 2 := by omega
      have hrec := ih (x / 2) (by omega) (y / 2) hhalf
      rw [diffLen_ne hxy, hrec, trailingOnes_odd ho, div_two_div_pow,
        div_two_div_pow]
      omega

/-! ## Bit length and the XOR spelling -/

/-- The bit length, zero at zero. -/
def bitlen (x : ℕ) : ℕ :=
  if _ : x = 0 then 0 else bitlen (x / 2) + 1
termination_by x
decreasing_by omega

theorem bitlen_zero : bitlen 0 = 0 := by
  rw [bitlen, dif_pos rfl]

theorem bitlen_pos {x : ℕ} (h : x ≠ 0) : bitlen x = bitlen (x / 2) + 1 := by
  rw [bitlen, dif_neg h]

/-- A halving distributes over XOR. -/
theorem xor_div_two (x y : ℕ) : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, ← Nat.testBit_add_one, ← Nat.testBit_add_one,
    ← Nat.testBit_add_one, Nat.testBit_xor]

theorem xor_eq_zero_iff {x y : ℕ} : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hbit := congrArg (fun z => Nat.testBit z i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at hbit
    cases hx : Nat.testBit x i <;> cases hy : Nat.testBit y i <;>
      simp_all
  · rintro rfl
    exact Nat.xor_self x

/-- The mismatch depth is the bit length of the XOR. -/
theorem diffLen_eq_bitlen_xor (f s : ℕ) : diffLen f s = bitlen (f ^^^ s) := by
  have key : ∀ n f s, f + s ≤ n → diffLen f s = bitlen (f ^^^ s) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f s hn
      by_cases h : f = s
      · subst h
        rw [diffLen_self, Nat.xor_self, bitlen_zero]
      · have hx : f ^^^ s ≠ 0 := fun hc => h (xor_eq_zero_iff.mp hc)
        have hrec := ih (f / 2 + s / 2) (by omega) (f / 2) (s / 2) (le_refl _)
        rw [diffLen_ne h, bitlen_pos hx, xor_div_two, hrec]
  exact key (f + s) f s (le_refl _)

/-! ## The exact walk length -/

/-- The length engine: over the stripped pair the loop count is
the mismatch depth plus the set bits of the shared high suffix. -/
theorem walkLen_closed : ∀ s f, f ≤ s →
    walkLen f s = diffLen f s + popCount (s / 2 ^ diffLen f s) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro f hfs
    by_cases hs : s = 0
    · subst hs
      have hf : f = 0 := by omega
      subst hf
      rw [walkLen_zero, diffLen_self, pow_zero, Nat.div_one, popCount_zero]
    · rcases Nat.mod_two_eq_zero_or_one f with hfe | hfo
      · by_cases hfsq : f = s
        · -- the equal arm strips the zero run and its closing one
          subst hfsq
          rw [walkLen_even_eq hs hfe rfl, diffLen_self, pow_zero, Nat.div_one]
          have hlt := shiftRight_trailingZeros_succ_lt hs
          have hrec := ih _ hlt (f / 2 ^ (trailingZeros f + 1)) (le_refl _)
          rw [diffLen_self, pow_zero, Nat.div_one] at hrec
          have hpc := popCount_realign hs
          omega
        · -- the right arm halves both indices
          have hrec := ih (s / 2) (by omega) (f / 2) (Nat.div_le_div_right hfs)
          rw [walkLen_right hs hfe hfsq, diffLen_ne hfsq, hrec,
            div_two_div_pow]
          omega
      · by_cases hfsq : f = s
        · -- the odd diagonal removes the low one
          subst hfsq
          rw [walkLen_odd hs hfo, diffLen_self, pow_zero, Nat.div_one]
          have hrec := ih (f / 2) (by omega) (f / 2) (le_refl _)
          rw [diffLen_self, pow_zero, Nat.div_one] at hrec
          have hpc := popCount_odd hfo
          omega
        · -- the odd left arm halves both indices
          have hrec := ih (s / 2) (by omega) (f / 2) (Nat.div_le_div_right hfs)
          rw [walkLen_odd hs hfo, diffLen_ne hfsq, hrec, div_two_div_pow]
          omega

/-- The closed form at the stripped pair: the verifier-forced
proof length is the seed indicator plus the mismatch depth plus the
set bits of the shared high suffix. -/
theorem consistencyLength_closed {m n : ℕ} (h1 : 1 ≤ m) (h2 : m < n) :
    consistencyLength m n =
      (if pow2 m then 0 else 1) +
        (diffLen ((m - 1) / 2 ^ trailingOnes (m - 1)) ((n - 1) / 2 ^ trailingOnes (m - 1)) +
          popCount ((n - 1) / 2 ^ trailingOnes (m - 1) /
            2 ^ diffLen ((m - 1) / 2 ^ trailingOnes (m - 1))
              ((n - 1) / 2 ^ trailingOnes (m - 1)))) := by
  unfold consistencyLength
  rw [walkLen_closed ((n - 1) / 2 ^ trailingOnes (m - 1))
    ((m - 1) / 2 ^ trailingOnes (m - 1)) (Nat.div_le_div_right (by omega))]

/-- The closed form in offset coordinates, additively spelled:
`t + L(m, n) = B + bitlen(M XOR N) + popcount(N >> bitlen(M XOR N))`
with `M = m - 1`, `N = n - 1`, `t` the trailing ones of `M`, and `B`
the non-power-of-two seed indicator. -/
theorem consistencyLength_closed_xor {m n : ℕ} (h1 : 1 ≤ m) (h2 : m < n) :
    trailingOnes (m - 1) + consistencyLength m n =
      (if pow2 m then 0 else 1) +
        (bitlen ((m - 1) ^^^ (n - 1)) +
          popCount ((n - 1) / 2 ^ bitlen ((m - 1) ^^^ (n - 1)))) := by
  have hsplit := diffLen_trailingOnes (m - 1) (n - 1) (by omega)
  rw [diffLen_eq_bitlen_xor (m - 1) (n - 1)] at hsplit
  have hdiv : (n - 1) / 2 ^ bitlen ((m - 1) ^^^ (n - 1)) =
      (n - 1) / 2 ^ trailingOnes (m - 1) /
        2 ^ diffLen ((m - 1) / 2 ^ trailingOnes (m - 1))
          ((n - 1) / 2 ^ trailingOnes (m - 1)) := by
    rw [hsplit, div_pow_div]
  rw [consistencyLength_closed h1 h2, hdiv]
  split_ifs <;> omega

/-- The generator's shape length carries the same closed form,
through the walk-shape equivalence: one formula prices `SUBPROOF`
and the verifier alike. -/
theorem shapeLen_closed {m n : ℕ} (h1 : 1 ≤ m) (h2 : m < n) :
    shapeLen m n true =
      (if pow2 m then 0 else 1) +
        (diffLen ((m - 1) / 2 ^ trailingOnes (m - 1)) ((n - 1) / 2 ^ trailingOnes (m - 1)) +
          popCount ((n - 1) / 2 ^ trailingOnes (m - 1) /
            2 ^ diffLen ((m - 1) / 2 ^ trailingOnes (m - 1))
              ((n - 1) / 2 ^ trailingOnes (m - 1)))) := by
  rw [shapeLen_eq_consistencyLength h1 h2]
  exact consistencyLength_closed h1 h2

/-! ## The verifier's work -/

/-- The node invocations the walk forces: a left arm combines the
sibling into both accumulators, a right arm into one. -/
def walkWork (f s : ℕ) : ℕ :=
  if _ : s = 0 then 0
  else if f % 2 = 1 then walkWork (f / 2) (s / 2) + 2
  else if f = s then
    walkWork (f / 2 ^ (trailingZeros f + 1)) (s / 2 ^ (trailingZeros f + 1)) + 2
  else walkWork (f / 2) (s / 2) + 1
termination_by s
decreasing_by
  · omega
  · subst f
    exact shiftRight_trailingZeros_succ_lt (by omega)
  · omega

theorem walkWork_zero {f : ℕ} : walkWork f 0 = 0 := by
  rw [walkWork, dif_pos rfl]

theorem walkWork_odd {f s : ℕ} (hs : s ≠ 0) (hf : f % 2 = 1) :
    walkWork f s = walkWork (f / 2) (s / 2) + 2 := by
  rw [walkWork, dif_neg hs, if_pos hf]

theorem walkWork_even_eq {f s : ℕ} (hs : s ≠ 0) (hf : f % 2 = 0) (hfs : f = s) :
    walkWork f s =
      walkWork (f / 2 ^ (trailingZeros f + 1)) (s / 2 ^ (trailingZeros f + 1)) + 2 := by
  rw [walkWork, dif_neg hs, if_neg (by omega), if_pos hfs]

theorem walkWork_right {f s : ℕ} (hs : s ≠ 0) (hf : f % 2 = 0) (hfs : f ≠ s) :
    walkWork f s = walkWork (f / 2) (s / 2) + 1 := by
  rw [walkWork, dif_neg hs, if_neg (by omega), if_neg hfs]

/-- The loop invariant: total work is the loop count plus the
set bits of the prefix index. Equivalently, the left-arm count is
exactly `popCount f`: an odd arm removes the low one, an equal arm
removes the one closing its zero run, a right arm removes a zero. -/
theorem walkWork_eq : ∀ s f, f ≤ s → walkWork f s = walkLen f s + popCount f := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro f hfs
    by_cases hs : s = 0
    · subst hs
      have hf : f = 0 := by omega
      subst hf
      rw [walkWork_zero, walkLen_zero, popCount_zero]
    · rcases Nat.mod_two_eq_zero_or_one f with hfe | hfo
      · by_cases hfsq : f = s
        · subst hfsq
          rw [walkWork_even_eq hs hfe rfl, walkLen_even_eq hs hfe rfl]
          have hlt := shiftRight_trailingZeros_succ_lt hs
          have hrec := ih _ hlt (f / 2 ^ (trailingZeros f + 1)) (le_refl _)
          have hpc := popCount_realign hs
          omega
        · rw [walkWork_right hs hfe hfsq, walkLen_right hs hfe hfsq]
          have hrec := ih (s / 2) (by omega) (f / 2) (Nat.div_le_div_right hfs)
          have hpc := popCount_even hfe
          omega
      · rw [walkWork_odd hs hfo, walkLen_odd hs hfo]
        have hrec := ih (s / 2) (by omega) (f / 2) (Nat.div_le_div_right hfs)
        have hpc := popCount_odd hfo
        omega

/-- The verifier's total node-invocation count for `1 ≤ m < n`. -/
def consistencyWork (m n : ℕ) : ℕ :=
  walkWork ((m - 1) / 2 ^ trailingOnes (m - 1)) ((n - 1) / 2 ^ trailingOnes (m - 1))

/-- The carry identity: the stripped index carries one fewer set bit
than the prefix count itself. -/
theorem popCount_pred_strip {m : ℕ} (h : 1 ≤ m) :
    popCount m = popCount ((m - 1) / 2 ^ trailingOnes (m - 1)) + 1 := by
  have hd := trailingOnes_decompose (m - 1)
  have he := shiftRight_trailingOnes_even (m - 1)
  set t := trailingOnes (m - 1) with ht
  set f := (m - 1) / 2 ^ t with hf
  have hm : m = 2 ^ t * (f + 1) := by omega
  rw [hm, popCount_two_pow_mul, popCount_succ_even he]

/-- The work formula, additively spelled:
`V(m, n) + 2 = L(m, n) + popcount(m) + [m is a power of two]`. -/
theorem consistencyWork_closed {m n : ℕ} (h1 : 1 ≤ m) (h2 : m < n) :
    consistencyWork m n + 2 =
      consistencyLength m n + popCount m + (if pow2 m then 1 else 0) := by
  unfold consistencyWork consistencyLength
  rw [walkWork_eq ((n - 1) / 2 ^ trailingOnes (m - 1))
    ((m - 1) / 2 ^ trailingOnes (m - 1)) (Nat.div_le_div_right (by omega))]
  have hpc := popCount_pred_strip h1
  split_ifs <;> omega

variable {α : Type*} (node : α → α → α)

/-- The cost functor: pair every digest with an invocation counter.
The node function is arbitrary; the counter adds one per call. -/
def costNode : α × ℕ → α × ℕ → α × ℕ :=
  fun a b => (node a.1 b.1, a.2 + b.2 + 1)

/-- Cost transport: an accepted run replays under the cost functor
with zero-cost siblings, and the final counters total exactly
`walkWork` over the starting index pair. Work is a function of the
index pair alone, never of digests. -/
theorem runWalk_costed :
    ∀ (P : List α) (a b fe fl : α) (x y f s g : ℕ),
      runWalk node (a, b) f s P = some (fe, fl, g, 0) →
      ∃ cE cL,
        runWalk (costNode node) ((a, x), (b, y)) f s (P.map fun sib => (sib, 0)) =
          some ((fe, cE), (fl, cL), g, 0) ∧ cE + cL = x + y + walkWork f s := by
  intro P
  induction P with
  | nil =>
    intro a b fe fl x y f s g h
    rw [runWalk_nil] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨x, y, ?_, ?_⟩
    · rw [List.map_nil, runWalk_nil]
    · have hw := walkWork_zero (f := f)
      omega
  | cons sib rest ih =>
    intro a b fe fl x y f s g h
    rw [runWalk_cons] at h
    rw [List.map_cons, runWalk_cons]
    by_cases hs : s = 0
    · rw [if_pos hs] at h
      exact absurd h (by simp)
    · rw [if_neg hs] at h
      rw [if_neg hs]
      by_cases houter : f % 2 = 1 ∨ f = s
      · rw [if_pos houter] at h
        rw [if_pos houter]
        by_cases hinner : f % 2 = 0
        · -- the equal left arm: both accumulators combine
          rw [if_pos hinner] at h
          rw [if_pos hinner]
          have hfs : f = s := by
            rcases houter with h1 | h1
            · omega
            · exact h1
          obtain ⟨cE, cL, hrun, hsum⟩ := ih _ _ _ _ (x + 1) (y + 1) _ _ _ h
          refine ⟨cE, cL, ?_, ?_⟩
          · simpa [costNode] using hrun
          · have hw := walkWork_even_eq hs hinner hfs
            rw [div_pow_div_two, div_pow_div_two] at hsum
            omega
        · -- the odd left arm: both accumulators combine
          rw [if_neg hinner] at h
          rw [if_neg hinner]
          obtain ⟨cE, cL, hrun, hsum⟩ := ih _ _ _ _ (x + 1) (y + 1) _ _ _ h
          refine ⟨cE, cL, ?_, ?_⟩
          · simpa [costNode] using hrun
          · have hfo : f % 2 = 1 := by omega
            have hw := walkWork_odd hs hfo
            omega
      · -- the right arm: one accumulator combines
        rw [if_neg houter] at h
        rw [if_neg houter]
        obtain ⟨cE, cL, hrun, hsum⟩ := ih _ _ _ _ x (y + 1) _ _ _ h
        have hfe : f % 2 = 0 := by omega
        have hfne : f ≠ s := fun hc => houter (Or.inr hc)
        refine ⟨cE, cL, ?_, ?_⟩
        · simpa [costNode] using hrun
        · have hw := walkWork_right hs hfe hfne
          omega

/-- Every accepted walk performs exactly `consistencyWork m n` node
invocations: the cost functor replays the run and totals the calls.
Both `verify` branches, the power-of-two head seed and the shipped
first proof element, consume this through their `walkAccept`. -/
theorem walkAccept_costed {m n : ℕ} {earlier later seed : α} {path : List α}
    (h : walkAccept node m n earlier later seed path) :
    ∃ cE cL,
      walkAccept (costNode node) m n (earlier, cE) (later, cL) (seed, 0)
        (path.map fun sib => (sib, 0)) ∧
        cE + cL = consistencyWork m n := by
  unfold walkAccept at h ⊢
  obtain ⟨cE0, cL0, fend, hrun, hce, hcl⟩ := h
  rw [hce, hcl] at hrun
  obtain ⟨cE, cL, hrun', hsum⟩ :=
    runWalk_costed node path seed seed earlier later 0 0 _ _ fend hrun
  refine ⟨cE, cL, ⟨(earlier, cE), (later, cL), fend, hrun', rfl, rfl⟩, ?_⟩
  unfold consistencyWork
  omega

/-! ## The adjacent step -/

/-- Trailing zeros of a positive value count the trailing ones of
its predecessor. -/
theorem trailingZeros_succ_pred : ∀ n, 1 ≤ n → trailingZeros n = trailingOnes (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have h2 : 1 ≤ n / 2 := by omega
      have hrec := ih (n / 2) (by omega) h2
      have e : (n - 1) / 2 = n / 2 - 1 := by omega
      rw [trailingZeros_even (by omega) he, hrec,
        trailingOnes_odd (by omega : (n - 1) % 2 = 1), e]
    · rw [trailingZeros_odd ho, trailingOnes_even (by omega : (n - 1) % 2 = 0)]

/-- Removing a positive number's low bit yields one more than removing its
predecessor's trailing-one run. -/
theorem succ_div_trailingZeros_eq {n : ℕ} (h : 1 ≤ n) :
    n / 2 ^ trailingZeros n =
      (n - 1) / 2 ^ trailingOnes (n - 1) + 1 := by
  have hdec := trailingOnes_decompose (n - 1)
  set t := trailingOnes (n - 1) with ht
  set f := (n - 1) / 2 ^ t with hf
  have hpow : (0 : ℕ) < 2 ^ t := by positivity
  have hn : n = 2 ^ t * (f + 1) := by omega
  rw [trailingZeros_succ_pred n h, ← ht]
  rw [hn, Nat.mul_div_cancel_left _ hpow]

/-- The adjacent consistency proof prices the odd part:
`L(n, n + 1) = [n is not a power of two] + popcount(n >> v2(n))`.
This is the exact per-edge cost of the densest checkpoint
schedule. -/
theorem consistencyLength_succ {n : ℕ} (h : 1 ≤ n) :
    consistencyLength n (n + 1) =
      (if pow2 n then 0 else 1) + popCount (n / 2 ^ trailingZeros n) := by
  unfold consistencyLength
  have hd := trailingOnes_decompose (n - 1)
  have he := shiftRight_trailingOnes_even (n - 1)
  set t := trailingOnes (n - 1) with ht
  set f := (n - 1) / 2 ^ t with hf
  have hpow : (0 : ℕ) < 2 ^ t := by positivity
  have hn : n = 2 ^ t * (f + 1) := by omega
  have hs : (n + 1 - 1) / 2 ^ t = f + 1 := by
    have e : n + 1 - 1 = 2 ^ t * (f + 1) := by omega
    rw [e, Nat.mul_div_cancel_left _ hpow]
  have hwalk : walkLen f (f + 1) = popCount (f / 2) + 1 := by
    have e2 : (f + 1) / 2 = f / 2 := by omega
    rw [walkLen_right (by omega) he (by omega), e2,
      walkLen_closed (f / 2) (f / 2) (le_refl _), diffLen_self, pow_zero,
      Nat.div_one]
    omega
  have hodd := succ_div_trailingZeros_eq h
  rw [← ht, ← hf] at hodd
  have hpc : popCount (f + 1) = popCount (f / 2) + 1 := by
    rw [popCount_succ_even he, popCount_even he]
  rw [hs, hwalk, hodd, hpc]

end MinervaOrder.HistoryTree

/-! The arithmetic layer adds no axioms beyond the Mathlib baseline. -/

/-- info: 'MinervaOrder.HistoryTree.popCount_realign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.popCount_realign

/-- info: 'MinervaOrder.HistoryTree.diffLen_trailingOnes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.diffLen_trailingOnes

/-- info: 'MinervaOrder.HistoryTree.xor_div_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.xor_div_two

/-- info: 'MinervaOrder.HistoryTree.diffLen_eq_bitlen_xor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.diffLen_eq_bitlen_xor

/-- info: 'MinervaOrder.HistoryTree.walkLen_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkLen_closed

/-- info: 'MinervaOrder.HistoryTree.consistencyLength_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.consistencyLength_closed

/-- info: 'MinervaOrder.HistoryTree.consistencyLength_closed_xor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.consistencyLength_closed_xor

/-- info: 'MinervaOrder.HistoryTree.shapeLen_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.shapeLen_closed

/-- info: 'MinervaOrder.HistoryTree.walkWork_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkWork_eq

/-- info: 'MinervaOrder.HistoryTree.popCount_pred_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.popCount_pred_strip

/-- info: 'MinervaOrder.HistoryTree.consistencyWork_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.consistencyWork_closed

/-- info: 'MinervaOrder.HistoryTree.runWalk_costed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.runWalk_costed

/-- info: 'MinervaOrder.HistoryTree.walkAccept_costed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkAccept_costed

/-- info: 'MinervaOrder.HistoryTree.trailingZeros_succ_pred' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.trailingZeros_succ_pred

/-- info: 'MinervaOrder.HistoryTree.succ_div_trailingZeros_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.succ_div_trailingZeros_eq

/-- info: 'MinervaOrder.HistoryTree.consistencyLength_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.consistencyLength_succ

/-- info: 'MinervaOrder.HistoryTree.popCount_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.popCount_zero

/-- info: 'MinervaOrder.HistoryTree.popCount_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.popCount_pos

/-- info: 'MinervaOrder.HistoryTree.popCount_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.popCount_even

/-- info: 'MinervaOrder.HistoryTree.popCount_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.popCount_odd

/-- info: 'MinervaOrder.HistoryTree.popCount_succ_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.popCount_succ_even

/-- info: 'MinervaOrder.HistoryTree.popCount_two_pow_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.popCount_two_pow_mul

/-- info: 'MinervaOrder.HistoryTree.diffLen_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.diffLen_self

/-- info: 'MinervaOrder.HistoryTree.diffLen_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.diffLen_ne

/-- info: 'MinervaOrder.HistoryTree.bitlen_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.bitlen_zero

/-- info: 'MinervaOrder.HistoryTree.bitlen_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.bitlen_pos

/-- info: 'MinervaOrder.HistoryTree.xor_eq_zero_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.xor_eq_zero_iff

/-- info: 'MinervaOrder.HistoryTree.walkWork_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkWork_zero

/-- info: 'MinervaOrder.HistoryTree.walkWork_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkWork_odd

/-- info: 'MinervaOrder.HistoryTree.walkWork_even_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkWork_even_eq

/-- info: 'MinervaOrder.HistoryTree.walkWork_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkWork_right
