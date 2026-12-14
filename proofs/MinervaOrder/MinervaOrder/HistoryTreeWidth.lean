/-
The RFC 9162 verifier at machine width (S645, ruling R-187).

The report priced five routes from finite-width verification to
the unbounded consistency family and found exactly one sound cheap
bridge: a width-parametric refinement from the ℕ walk to a
machine-register walk, with no exhaustive run anywhere. This module
is that bridge, the report's Route D.

`machineWalk` mirrors the RFC 9162 verifier loop over
`BitVec W` registers: machine shifts, machine parity, machine
equality, and the guarded predecessor. The intrinsics
`trailing_ones`, `trailing_zeros`, and `is_power_of_two` enter at
specification altitude, as the ℕ functions applied to the register
value; that is the altitude at which the extraction lane axiomatizes
externals (rulings R-177 and R-183). `machineVerify_iff` transfers
acceptance and every refusal path between `machineVerify` and the ℕ
`verify` with no side condition: a `BitVec W` input is its own width
certificate. Every bounded claim is then a corollary of the
unbounded theorems, so the machine word width never enters as a
quotient.

The three R-183 reductions are kernel theorems here:

* register-width shift budget: `register_shift_budget`, from the
  pointwise bounds `trailingOnes_lt_width` and
  `trailingZeros_lt_width`;
* per-loop unwind: `walkLen_le_width`, at most `W` transitions,
  with `machineWalk_unwind` the execution bound: at most `W + 1`
  loop entries, the terminal refusal entry included;
* bounded proof-length container: `consistencyLength_le_width`, at
  most `W + 1` proof words, exact by the recorded witnesses, with
  `machineVerify_refuses_long` closing the container. This
  discharges the third reduction for width-bounded claims only; the
  R-185 rule stands, and no width bound is a quotient for a claim
  beyond the width.

The conclusions quantify over this Lean machine model, never over
Rust source, a compiler, or a binary (ruling R-133).
-/
import MinervaOrder.HistoryTreeCompleteness

namespace MinervaOrder

namespace HistoryTree

/-! ## Width bounds for the trailing-bit operations

The seed realignment shifts by `trailing_ones (m - 1)`, the equal arm
by `trailing_zeros f` and one. Rust refuses shift amounts at or above
the register width; these bounds discharge that precondition on the
whole reachable domain, so the machine shift, the logical shift, and
division by a power of two agree at every shift the verifier
performs. -/

theorem trailingOnes_lt_width {W x : ℕ} (h : x + 1 < 2 ^ W) : trailingOnes x < W := by
  by_contra hc
  have h1 := two_pow_trailingOnes_le x
  have h2 : (2 : ℕ) ^ W ≤ 2 ^ trailingOnes x := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem trailingZeros_lt_width {W x : ℕ} (h0 : x ≠ 0) (h : x < 2 ^ W) :
    trailingZeros x < W := by
  by_contra hc
  have h1 := two_pow_trailingZeros_le h0
  have h2 : (2 : ℕ) ^ W ≤ 2 ^ trailingZeros x := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Register-width shift budget, the first R-183 reduction. Under the
shipped precondition `1 ≤ m ≤ n` with `n` representable at width `W`,
the seed realignment amount stays below `W`; and at every loop state,
whose registers never exceed `n - 1` because every arm divides, the
unit shift and the equal-arm realignment amount stay below `W`. The
per-state register bound is the walk's monotone-division invariant,
witnessed by `runWalk_final_le` along any consumed prefix. -/
theorem register_shift_budget {W m n : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ n) (hn : n < 2 ^ W) :
    trailingOnes (m - 1) < W ∧
      ∀ f s : ℕ, f ≤ n - 1 → s ≤ n - 1 → s ≠ 0 →
        1 < W ∧ (f ≠ 0 → trailingZeros f < W) := by
  refine ⟨trailingOnes_lt_width (by omega), fun f s hf hs hs0 => ⟨?_, fun hf0 => ?_⟩⟩
  · by_contra hc
    have hp : (2 : ℕ) ^ W ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
    have hp1 : (2 : ℕ) ^ 1 = 2 := by norm_num
    omega
  · exact trailingZeros_lt_width hf0 (by omega)

/-! ## The unwind bound and the proof-length quotient

The total counter at least halves at every arm, so the loop runs at
most `log₂ s + 1` times. These are the second and third R-183
reductions: the walk exhausts within `W` iterations, and no accepted
transcript holds more than `W + 1` words. -/

theorem walkLen_le_log (s : ℕ) : ∀ f, s ≠ 0 → walkLen f s ≤ Nat.log 2 s + 1 := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro f hs
    by_cases hodd : f % 2 = 1
    · rw [walkLen_odd hs hodd]
      by_cases hz : s / 2 = 0
      · rw [hz, walkLen_zero]
        omega
      · have hrec := ih (s / 2) (Nat.div_lt_self (by omega) (by omega)) (f / 2) hz
        have hlog := Nat.log_div_base 2 s
        have hpos : 0 < Nat.log 2 s := Nat.log_pos (by omega) (by omega)
        omega
    · by_cases heq : f = s
      · subst heq
        rw [walkLen_even_eq hs (by omega) rfl]
        have hpow : (2 : ℕ) ≤ 2 ^ (trailingZeros f + 1) := by
          have := Nat.pow_le_pow_right (show 0 < 2 by omega)
            (show 1 ≤ trailingZeros f + 1 by omega)
          simpa using this
        by_cases hz : f / 2 ^ (trailingZeros f + 1) = 0
        · rw [hz, walkLen_zero]
          omega
        · have hrec := ih (f / 2 ^ (trailingZeros f + 1))
            (shiftRight_trailingZeros_succ_lt hs)
            (f / 2 ^ (trailingZeros f + 1)) hz
          have hle : f / 2 ^ (trailingZeros f + 1) ≤ f / 2 :=
            Nat.div_le_div_left hpow (by omega)
          have hmono := Nat.log_mono_right (b := 2) hle
          have hlog := Nat.log_div_base 2 f
          have hpos : 0 < Nat.log 2 f := by
            refine Nat.log_pos (by omega) ?_
            have := Nat.div_le_self f 2
            omega
          omega
      · rw [walkLen_right hs (by omega) heq]
        by_cases hz : s / 2 = 0
        · rw [hz, walkLen_zero]
          omega
        · have hrec := ih (s / 2) (Nat.div_lt_self (by omega) (by omega)) (f / 2) hz
          have hlog := Nat.log_div_base 2 s
          have hpos : 0 < Nat.log 2 s := Nat.log_pos (by omega) (by omega)
          omega

/-- The per-loop unwind assertion, the second R-183 reduction: a
total counter representable at width `W` exhausts within `W`
transitions, for every prefix register. The execution bound with the
terminal refusal entry included is `machineWalk_unwind`. -/
theorem walkLen_le_width {W f s : ℕ} (h : s < 2 ^ W) : walkLen f s ≤ W := by
  by_cases hs : s = 0
  · rw [hs, walkLen_zero]
    omega
  · have h1 := walkLen_le_log s f hs
    have h2 : Nat.log 2 s < W := Nat.log_lt_of_lt_pow hs h
    omega

/-- The bounded proof-length container, discharging the third R-183
reduction for width-bounded claims: when the later size is
representable at width `W`, the accepted proof length is at most
`W + 1`. The bound is exact; see the recorded witnesses. Together
with `verify_wrong_length` this sizes every finite proof container
without omitting a candidate. It is not the R-185 quotient: a claim
quantifying beyond the width still requires a checked automaton or
representation dimension bound, never the machine word. -/
theorem consistencyLength_le_width {W m n : ℕ} (hn : n < 2 ^ W) :
    consistencyLength m n ≤ W + 1 := by
  unfold consistencyLength
  have hb : (n - 1) / 2 ^ trailingOnes (m - 1) < 2 ^ W :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hw := walkLen_le_width (f := (m - 1) / 2 ^ trailingOnes (m - 1)) hb
  by_cases hp : pow2 m
  · rw [if_pos hp]
    omega
  · rw [if_neg hp]
    omega

variable {α : Type*} (ε : α) (node : α → α → α) {W : ℕ}

/-! ## The register walk at machine width

The walk state moves to `BitVec W`. Register operations are machine
operations: logical shifts, bitwise parity, equality, and the zero
test. The trailing-bit intrinsics are specified as the ℕ functions of
the register value. -/

/-- The equal-arm realignment amount: the specification of
`trailing_zeros` on the nonzero registers the loop reaches there. -/
def machineAlign (x : BitVec W) : ℕ := trailingZeros x.toNat

/-- One pass of the shipped verifier loop over machine registers.
Mirrors `runWalk` arm for arm and the verifier operation
for operation: the equal arm realigns by `machineAlign` and then
takes the shared unit shift, exactly as the shipped loop shifts
twice. -/
def machineWalk (node : α → α → α) :
    α × α → BitVec W → BitVec W → List α → Option (α × α × BitVec W × BitVec W)
  | (fe, fl), f, s, [] => some (fe, fl, f, s)
  | (fe, fl), f, s, sib :: rest =>
    if s = 0#W then none
    else if f &&& 1#W = 1#W ∨ f = s then
      if f &&& 1#W = 0#W then
        machineWalk node (node sib fe, node sib fl)
          (f >>> machineAlign f >>> 1) (s >>> machineAlign f >>> 1) rest
      else machineWalk node (node sib fe, node sib fl) (f >>> 1) (s >>> 1) rest
    else machineWalk node (fe, node fl sib) (f >>> 1) (s >>> 1) rest

theorem machineWalk_nil (fe fl : α) (f s : BitVec W) :
    machineWalk node (fe, fl) f s [] = some (fe, fl, f, s) := rfl

theorem machineWalk_cons (fe fl : α) (f s : BitVec W) (sib : α) (rest : List α) :
    machineWalk node (fe, fl) f s (sib :: rest) =
      if s = 0#W then none
      else if f &&& 1#W = 1#W ∨ f = s then
        if f &&& 1#W = 0#W then
          machineWalk node (node sib fe, node sib fl)
            (f >>> machineAlign f >>> 1) (s >>> machineAlign f >>> 1) rest
        else machineWalk node (node sib fe, node sib fl) (f >>> 1) (s >>> 1) rest
      else machineWalk node (fe, node fl sib) (f >>> 1) (s >>> 1) rest := rfl

/-! ## Register transport

Each machine operation agrees with its ℕ counterpart through
`BitVec.toNat`. Right shifts only shrink, so no reduction ever needs
a modulus. -/

theorem ofNat_toNat_self (x : BitVec W) : BitVec.ofNat W x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem toNat_shift (x : BitVec W) (k : ℕ) : (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem bv_eq_zero_iff (s : BitVec W) : s = 0#W ↔ s.toNat = 0 := by
  rw [BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.zero_mod]

theorem and_one_eq_one_iff (hW : W ≠ 0) (f : BitVec W) :
    f &&& 1#W = 1#W ↔ f.toNat % 2 = 1 := by
  rw [BitVec.toNat_eq, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.one_lt_two_pow_iff.mpr hW), Nat.and_one_is_mod]

theorem and_one_eq_zero_iff (hW : W ≠ 0) (f : BitVec W) :
    f &&& 1#W = 0#W ↔ f.toNat % 2 = 0 := by
  rw [BitVec.toNat_eq, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.one_lt_two_pow_iff.mpr hW), Nat.and_one_is_mod,
    BitVec.toNat_ofNat, Nat.zero_mod]

/-! ## The walk transfer -/

/-- The walk's registers never grow: every arm divides. This is the
monotone-division invariant behind `register_shift_budget`; with
`runWalk_append_of_run` it bounds every intermediate state. -/
theorem runWalk_final_le (path : List α) :
    ∀ (acc : α × α) (f s : ℕ) {fe fl f' s'},
      runWalk node acc f s path = some (fe, fl, f', s') → f' ≤ f ∧ s' ≤ s := by
  induction path with
  | nil =>
    intro acc f s fe fl f' s' h
    obtain ⟨a1, a2⟩ := acc
    rw [runWalk_nil] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    omega
  | cons sib rest ih =>
    intro acc f s fe fl f' s' h
    obtain ⟨a1, a2⟩ := acc
    rw [runWalk_cons] at h
    by_cases hs : s = 0
    · rw [if_pos hs] at h
      exact absurd h (by simp)
    · rw [if_neg hs] at h
      have hhalf : f / 2 ≤ f := Nat.div_le_self f 2
      have shalf : s / 2 ≤ s := Nat.div_le_self s 2
      by_cases houter : f % 2 = 1 ∨ f = s
      · rw [if_pos houter] at h
        by_cases hinner : f % 2 = 0
        · rw [if_pos hinner] at h
          have hrec := ih _ _ _ h
          have hle1 : f / 2 ^ trailingZeros f / 2 ≤ f :=
            le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)
          have hle2 : s / 2 ^ trailingZeros f / 2 ≤ s :=
            le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)
          omega
        · rw [if_neg hinner] at h
          have hrec := ih _ _ _ h
          omega
      · rw [if_neg houter] at h
        have hrec := ih _ _ _ h
        omega

/-- The loop is insensitive to a candidate beyond `walkLen + 1`
elements: it accepts by exhaustion within `walkLen` transitions or
refuses at the terminal zero guard, the one extra entry. -/
theorem runWalk_take (path : List α) :
    ∀ (acc : α × α) (f s : ℕ),
      runWalk node acc f s path =
        runWalk node acc f s (path.take (walkLen f s + 1)) := by
  induction path with
  | nil =>
    intro acc f s
    rw [List.take_nil]
  | cons sib rest ih =>
    intro acc f s
    obtain ⟨a1, a2⟩ := acc
    by_cases hs : s = 0
    · subst hs
      rw [walkLen_zero, List.take_succ_cons, List.take_zero,
        runWalk_cons, runWalk_cons, if_pos rfl, if_pos rfl]
    · by_cases hodd : f % 2 = 1
      · rw [walkLen_odd hs hodd, List.take_succ_cons,
          runWalk_cons, runWalk_cons, if_neg hs, if_neg hs,
          if_pos (Or.inl hodd), if_pos (Or.inl hodd),
          if_neg (by omega : ¬f % 2 = 0), if_neg (by omega : ¬f % 2 = 0)]
        exact ih _ _ _
      · by_cases heq : f = s
        · rw [walkLen_even_eq hs (by omega) heq, List.take_succ_cons,
            runWalk_cons, runWalk_cons, if_neg hs, if_neg hs,
            if_pos (Or.inr heq), if_pos (Or.inr heq),
            if_pos (by omega : f % 2 = 0), if_pos (by omega : f % 2 = 0)]
          simp only [div_pow_div_two]
          exact ih _ _ _
        · rw [walkLen_right hs (by omega) heq, List.take_succ_cons,
            runWalk_cons, runWalk_cons, if_neg hs, if_neg hs,
            if_neg (by omega : ¬(f % 2 = 1 ∨ f = s)),
            if_neg (by omega : ¬(f % 2 = 1 ∨ f = s))]
          exact ih _ _ _

/-- Loop-entry unwind for representable counters: the run reads at
most `W + 1` candidate elements, `W` transitions plus the terminal
refusal entry. -/
theorem runWalk_unwind {W f s : ℕ} (h : s < 2 ^ W) (acc : α × α) (path : List α) :
    runWalk node acc f s path = runWalk node acc f s (path.take (W + 1)) := by
  have hwl := walkLen_le_width (W := W) (f := f) h
  have hmin : min (walkLen f s + 1) (W + 1) = walkLen f s + 1 := by omega
  rw [runWalk_take node path acc f s, runWalk_take node (path.take (W + 1)) acc f s,
    List.take_take, hmin]

/-- Rebuild a machine result from a walk result: accumulators pass
through and the registers re-encode at width `W`. -/
def encodeResult (W : ℕ) : α × α × ℕ × ℕ → α × α × BitVec W × BitVec W :=
  fun r => (r.1, r.2.1, BitVec.ofNat W r.2.2.1, BitVec.ofNat W r.2.2.2)

/-- The machine walk is the ℕ walk read through `toNat`, with no side
condition: a `BitVec W` register is its own width certificate. -/
theorem machineWalk_runWalk (path : List α) :
    ∀ (acc : α × α) (f s : BitVec W),
      machineWalk node acc f s path =
        (runWalk node acc f.toNat s.toNat path).map (encodeResult W) := by
  induction path with
  | nil =>
    intro acc f s
    obtain ⟨a1, a2⟩ := acc
    rw [machineWalk_nil, runWalk_nil]
    show some (a1, a2, f, s) = some (a1, a2, BitVec.ofNat W f.toNat, BitVec.ofNat W s.toNat)
    rw [ofNat_toNat_self, ofNat_toNat_self]
  | cons sib rest ih =>
    intro acc f s
    obtain ⟨a1, a2⟩ := acc
    rw [machineWalk_cons, runWalk_cons]
    by_cases hs : s.toNat = 0
    · rw [if_pos ((bv_eq_zero_iff s).mpr hs), if_pos hs]
      rfl
    · have hW : W ≠ 0 := by
        intro hzero
        have hlt := s.isLt
        have hone : (2 : ℕ) ^ W = 1 := by rw [hzero, pow_zero]
        omega
      rw [if_neg (fun hc => hs ((bv_eq_zero_iff s).mp hc)), if_neg hs]
      have houter_iff : (f &&& 1#W = 1#W ∨ f = s) ↔
          (f.toNat % 2 = 1 ∨ f.toNat = s.toNat) :=
        or_congr (and_one_eq_one_iff hW f) BitVec.toNat_eq
      have hfo : (f >>> 1).toNat = f.toNat / 2 := by
        rw [toNat_shift, pow_one]
      have hso : (s >>> 1).toNat = s.toNat / 2 := by
        rw [toNat_shift, pow_one]
      by_cases houter : f.toNat % 2 = 1 ∨ f.toNat = s.toNat
      · rw [if_pos (houter_iff.mpr houter), if_pos houter]
        by_cases hinner : f.toNat % 2 = 0
        · have hfa : (f >>> machineAlign f >>> 1).toNat =
              f.toNat / 2 ^ trailingZeros f.toNat / 2 := by
            rw [toNat_shift, toNat_shift, pow_one, machineAlign]
          have hsa : (s >>> machineAlign f >>> 1).toNat =
              s.toNat / 2 ^ trailingZeros f.toNat / 2 := by
            rw [toNat_shift, toNat_shift, pow_one, machineAlign]
          rw [if_pos ((and_one_eq_zero_iff hW f).mpr hinner), if_pos hinner,
            ih (node sib a1, node sib a2) (f >>> machineAlign f >>> 1)
              (s >>> machineAlign f >>> 1), hfa, hsa]
        · rw [if_neg (fun hc => hinner ((and_one_eq_zero_iff hW f).mp hc)),
            if_neg hinner, ih (node sib a1, node sib a2) (f >>> 1) (s >>> 1), hfo, hso]
      · rw [if_neg (fun hc => houter (houter_iff.mp hc)), if_neg houter,
          ih (a1, node a2 sib) (f >>> 1) (s >>> 1), hfo, hso]

/-- The machine loop never inspects a candidate beyond `W + 1`
elements: `W` transitions and the terminal refusal entry. A bounded
harness that unrolls `W + 1` slots computes the exact semantics of
every candidate, of any length. This is the execution-level unwind;
`walkLen_le_width` is the transition bound. -/
theorem machineWalk_unwind (acc : α × α) (f s : BitVec W) (path : List α) :
    machineWalk node acc f s path = machineWalk node acc f s (path.take (W + 1)) := by
  rw [machineWalk_runWalk node path acc f s,
    machineWalk_runWalk node (path.take (W + 1)) acc f s,
    runWalk_unwind node s.isLt acc path]

/-! ## The verifier at machine width -/

/-- Loop acceptance over machine registers: the seed and both size
registers realign by the machine trailing-one count, the walk
consumes the whole path, and the total register exhausts. Mirrors
`walkAccept` and the shipped pre-loop normalization. -/
def machineWalkAccept (node : α → α → α) (m n : BitVec W)
    (earlier later seed : α) (path : List α) : Prop :=
  ∃ climbedEarlier climbedLater final,
    machineWalk node (seed, seed)
      ((m - 1#W) >>> trailingOnes (m - 1#W).toNat)
      ((n - 1#W) >>> trailingOnes (m - 1#W).toNat) path =
      some (climbedEarlier, climbedLater, final, 0#W) ∧
    climbedEarlier = earlier ∧ climbedLater = later

/-- The shipped `verify_consistency` over machine registers, with the
house boundary policy: zero and overshooting prefixes refuse, the
equal case demands an empty proof and equal heads, and the seed comes
from the claimed earlier head exactly at a power-of-two prefix. The
power test is the specification of `is_power_of_two`. -/
def machineVerify (node : α → α → α) (m n : BitVec W)
    (earlier later : α) (proof : List α) : Prop :=
  if m = 0#W ∨ n < m then False
  else if m = n then proof = [] ∧ earlier = later
  else if pow2 m.toNat then machineWalkAccept node m n earlier later earlier proof
  else
    match proof with
    | [] => False
    | seed :: path => machineWalkAccept node m n earlier later seed path

theorem machineWalkAccept_iff (m n : BitVec W) (earlier later seed : α)
    (path : List α) (h1 : 1 ≤ m.toNat) (h2 : m.toNat ≤ n.toNat) :
    machineWalkAccept node m n earlier later seed path ↔
      walkAccept node m.toNat n.toNat earlier later seed path := by
  have hW : W ≠ 0 := by
    intro hzero
    have hlt := m.isLt
    have hone : (2 : ℕ) ^ W = 1 := by rw [hzero, pow_zero]
    omega
  have hone : (1#W).toNat = 1 := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow_iff.mpr hW)
  have hm1 : (m - 1#W).toNat = m.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hone]; omega), hone]
  have hn1 : (n - 1#W).toNat = n.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hone]; omega), hone]
  unfold machineWalkAccept walkAccept
  rw [machineWalk_runWalk, toNat_shift, toNat_shift, hm1, hn1]
  have hS : (n.toNat - 1) / 2 ^ trailingOnes (m.toNat - 1) < 2 ^ W :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by have := n.isLt; omega)
  constructor
  · rintro ⟨ce, cl, ff, hmap, he, hl⟩
    cases hrun : runWalk node (seed, seed) ((m.toNat - 1) / 2 ^ trailingOnes (m.toNat - 1))
        ((n.toNat - 1) / 2 ^ trailingOnes (m.toNat - 1)) path with
    | none =>
      rw [hrun] at hmap
      exact absurd hmap (by simp)
    | some r =>
      obtain ⟨ce', cl', f', s'⟩ := r
      rw [hrun] at hmap
      have hmap' : (ce', cl', BitVec.ofNat W f', BitVec.ofNat W s') =
          (ce, cl, ff, 0#W) := Option.some.inj hmap
      simp only [Prod.mk.injEq] at hmap'
      obtain ⟨he', hl', -, hs'⟩ := hmap'
      have hsle := (runWalk_final_le node path _ _ _ hrun).2
      have hs0 : s' = 0 := by
        have hcast := congrArg BitVec.toNat hs'
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod,
          Nat.mod_eq_of_lt (by omega)] at hcast
        exact hcast
      exact ⟨ce', cl', f', by rw [hs0], he' ▸ he, hl' ▸ hl⟩
  · rintro ⟨ce, cl, ff, hrun, he, hl⟩
    refine ⟨ce, cl, BitVec.ofNat W ff, ?_, he, hl⟩
    rw [hrun]
    rfl

/-- The transfer: machine verification is ℕ verification, acceptance
and every refusal path alike, for every machine input. The shipped
registers are `u64` on every target (`TreeSize` wraps a `u64`), so
`W` instantiates at 64. -/
theorem machineVerify_iff (m n : BitVec W) (earlier later : α) (proof : List α) :
    machineVerify node m n earlier later proof ↔
      verify node m.toNat n.toNat earlier later proof := by
  have hg_iff : (m = 0#W ∨ n < m) ↔ (m.toNat = 0 ∨ n.toNat < m.toNat) :=
    or_congr (bv_eq_zero_iff m) BitVec.lt_def
  unfold machineVerify verify
  by_cases hg : m.toNat = 0 ∨ n.toNat < m.toNat
  · rw [if_pos (hg_iff.mpr hg), if_pos hg]
  · rw [if_neg (fun hc => hg (hg_iff.mp hc)), if_neg hg]
    by_cases heq : m.toNat = n.toNat
    · rw [if_pos (BitVec.toNat_eq.mpr heq), if_pos heq]
    · rw [if_neg (fun hc => heq (BitVec.toNat_eq.mp hc)), if_neg heq]
      have h1 : 1 ≤ m.toNat := by omega
      have h2 : m.toNat ≤ n.toNat := by omega
      by_cases hp : pow2 m.toNat
      · rw [if_pos hp, if_pos hp]
        exact machineWalkAccept_iff node m n earlier later earlier proof h1 h2
      · rw [if_neg hp, if_neg hp]
        cases proof with
        | nil => rfl
        | cons seed path =>
          exact machineWalkAccept_iff node m n earlier later seed path h1 h2

/-- The ℕ-side spelling: representable sizes round-trip through the
encoder, so the bounded family quantifies over plain naturals. -/
theorem machineVerify_ofNat_iff {m n : ℕ} (hm : m < 2 ^ W) (hn : n < 2 ^ W)
    (earlier later : α) (proof : List α) :
    machineVerify node (BitVec.ofNat W m) (BitVec.ofNat W n) earlier later proof ↔
      verify node m n earlier later proof := by
  rw [machineVerify_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn]

/-! ## Bounded corollaries

The statements a word-size-exhaustive run would have sought, derived
with no enumeration. Each is the unbounded theorem read through the
transfer. -/

/-- Positive strict machine acceptance fixes the transcript length exactly. -/
theorem machineVerify_length_eq {m n : BitVec W} {earlier later : α}
    {proof : List α} (h : machineVerify node m n earlier later proof)
    (h1 : 1 ≤ m.toNat) (h2 : m.toNat < n.toNat) :
    proof.length = consistencyLength m.toNat n.toNat :=
  verify_length node h1 h2 ((machineVerify_iff node m n earlier later proof).mp h)

/-- Every accepted machine transcript holds at most `W + 1` words. -/
theorem machineVerify_length_le {m n : BitVec W} {earlier later : α} {proof : List α}
    (h : machineVerify node m n earlier later proof) : proof.length ≤ W + 1 := by
  have hv := (machineVerify_iff node m n earlier later proof).mp h
  by_cases hg : m.toNat = 0 ∨ n.toNat < m.toNat
  · exfalso
    unfold verify at hv
    rw [if_pos hg] at hv
    exact hv
  · by_cases heq : m.toNat = n.toNat
    · have hnil : proof = [] := by
        unfold verify at hv
        rw [if_neg hg, if_pos heq] at hv
        exact hv.1
      simp [hnil]
    · have hlen : proof.length = consistencyLength m.toNat n.toNat :=
        machineVerify_length_eq node h (by omega) (by omega)
      have hle := consistencyLength_le_width (W := W) (m := m.toNat) n.isLt
      omega

/-- The container is closed: no proof beyond `W + 1` words is ever
accepted, so a bounded harness sized by the quotient omits no
candidate. -/
theorem machineVerify_refuses_long {m n : BitVec W} {earlier later : α}
    {proof : List α} (hlen : W + 1 < proof.length) :
    ¬machineVerify node m n earlier later proof :=
  fun h => absurd (machineVerify_length_le node h) (by omega)

/-- Wrong-length refusal at machine width, for arbitrary digests and
claimed heads. -/
theorem machineVerify_wrong_length {m n : BitVec W} (earlier later : α)
    (proof : List α) (h1 : 1 ≤ m.toNat) (h2 : m.toNat < n.toNat)
    (hlen : proof.length ≠ consistencyLength m.toNat n.toNat) :
    ¬machineVerify node m n earlier later proof :=
  fun accepted => hlen (machineVerify_length_eq node accepted h1 h2)

/-- Bounded completeness: the machine verifier accepts every
generated consistency proof whose sizes are representable at width
`W`. A corollary of unconditional completeness, not of any
enumeration. -/
theorem machineVerify_subproof (l : List α) (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ l.length)
    (hn : l.length < 2 ^ W) :
    machineVerify node (BitVec.ofNat W m) (BitVec.ofNat W l.length)
      (head ε node (l.take m)) (head ε node l) (subproof ε node l m true) := by
  rw [machineVerify_ofNat_iff node (by omega) hn]
  exact verify_subproof ε node l m h1 h2

/-- The shipped width, 64: the registers are `u64` on every target,
so every accepted transcript holds at most 65 digest words. -/
example {m n : BitVec 64} {earlier later : α} {proof : List α}
    (h : machineVerify node m n earlier later proof) : proof.length ≤ 65 := by
  have := machineVerify_length_le node h
  omega

/-- At width 32, at most 33 digest words. No shipped register has
this width. -/
example {m n : BitVec 32} {earlier later : α} {proof : List α}
    (h : machineVerify node m n earlier later proof) : proof.length ≤ 33 := by
  have := machineVerify_length_le node h
  omega

end HistoryTree

end MinervaOrder

/-! The `W + 1` container bound is exact. At width three, the pair
`(5, 7)` forces four words; at the shipped width 64,
`(3, 2 ^ 63 + 1)` forces sixty-five; at width 32,
`(3, 2 ^ 31 + 1)` forces thirty-three. -/

/-- info: 4 -/
#guard_msgs in
#eval MinervaOrder.HistoryTree.consistencyLength 5 7

/-- info: 65 -/
#guard_msgs in
#eval MinervaOrder.HistoryTree.consistencyLength 3 (2 ^ 63 + 1)

/-- info: 33 -/
#guard_msgs in
#eval MinervaOrder.HistoryTree.consistencyLength 3 (2 ^ 31 + 1)

/-! Axiom reports. -/

/-- info: 'MinervaOrder.HistoryTree.trailingOnes_lt_width' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.trailingOnes_lt_width

/-- info: 'MinervaOrder.HistoryTree.trailingZeros_lt_width' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.trailingZeros_lt_width

/-- info: 'MinervaOrder.HistoryTree.register_shift_budget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.register_shift_budget

/-- info: 'MinervaOrder.HistoryTree.walkLen_le_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkLen_le_log

/-- info: 'MinervaOrder.HistoryTree.walkLen_le_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkLen_le_width

/-- info: 'MinervaOrder.HistoryTree.consistencyLength_le_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.consistencyLength_le_width

/-- info: 'MinervaOrder.HistoryTree.machineWalk_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.machineWalk_nil

/-- info: 'MinervaOrder.HistoryTree.machineWalk_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.machineWalk_cons

/-- info: 'MinervaOrder.HistoryTree.ofNat_toNat_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.ofNat_toNat_self

/-- info: 'MinervaOrder.HistoryTree.toNat_shift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.toNat_shift

/-- info: 'MinervaOrder.HistoryTree.bv_eq_zero_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.bv_eq_zero_iff

/-- info: 'MinervaOrder.HistoryTree.and_one_eq_one_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.and_one_eq_one_iff

/-- info: 'MinervaOrder.HistoryTree.and_one_eq_zero_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.and_one_eq_zero_iff

/-- info: 'MinervaOrder.HistoryTree.runWalk_final_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.runWalk_final_le

/-- info: 'MinervaOrder.HistoryTree.machineWalk_runWalk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.machineWalk_runWalk

/-- info: 'MinervaOrder.HistoryTree.runWalk_take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.runWalk_take

/-- info: 'MinervaOrder.HistoryTree.runWalk_unwind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.runWalk_unwind

/-- info: 'MinervaOrder.HistoryTree.machineWalk_unwind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.machineWalk_unwind

/-- info: 'MinervaOrder.HistoryTree.machineWalkAccept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.machineWalkAccept_iff

/-- info: 'MinervaOrder.HistoryTree.machineVerify_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.machineVerify_iff

/-- info: 'MinervaOrder.HistoryTree.machineVerify_ofNat_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.machineVerify_ofNat_iff

/-- info: 'MinervaOrder.HistoryTree.machineVerify_length_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.machineVerify_length_eq

/-- info: 'MinervaOrder.HistoryTree.machineVerify_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.machineVerify_length_le

/-- info: 'MinervaOrder.HistoryTree.machineVerify_refuses_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.machineVerify_refuses_long

/-- info: 'MinervaOrder.HistoryTree.machineVerify_wrong_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.machineVerify_wrong_length

/-- info: 'MinervaOrder.HistoryTree.machineVerify_subproof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.machineVerify_subproof
