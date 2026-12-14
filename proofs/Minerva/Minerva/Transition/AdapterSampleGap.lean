import Minerva.Transition.AdapterSampleSplitSize
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false

/-!
# An explicit family with separated-set bound 2 and exponentially many memories

## The question

The non-claims of `AdapterSample` leave open a gap between the cheap lower bound, the largest
pairwise separated set, and the least number of memories of a completing machine. Is there an
explicit family of samples on which the separated-set bound stays bounded while the minimum
outgrows every polynomial in the depth, with no complexity assumption?

## What the module owns

* `farSample r`: `cayleySample (3 r) (far r)`, the sample of the graph on the words of length
  `3 r` in which two words are adjacent when their Hamming distance exceeds `2 r`; depth
  `6 r + 1`, leaves only.
* `farSample_sepBound`, `farSample_sep`, `farSample_card`, `farSample_gap`,
  `farSample_superpoly`, `farSample_card_ball`, `farSample_card_tight`, `farSample_317`,
  `farSample_gap_tight`, `farSample_leaves`.

## The answer

Yes. Separated sets have at most two words (`farSample_sepBound`, from `far_triangle`), and two
is reached for `r > 0` (`farSample_sep`). Every completing machine with `n` memories has
`2 ^ (3 r) ≤ ball (3 r) r * n` (`farSample_card_ball`, by Kleitman's theorem), so
`32 ^ r ≤ 27 ^ r * n` (`farSample_card_tight`); at depth 145 it has at least 317 memories
(`farSample_317`), and from `r = 24` more than `2 (L + 1)` (`farSample_gap_tight`). The weaker
bound `256 ^ r ≤ 243 ^ r * n ^ 2` (`farSample_card`) gives the gap from `r = 320`
(`farSample_gap`) and, for every `c`, `n > (L + 1) ^ c` from some `r` on (`farSample_superpoly`,
an exponential against a polynomial). An accepted split certifying `k` has at least
`2 ^ ⌈(k - 2) / (6 r + 2)⌉` leaves (`farSample_leaves`): certifying the colouring bound by a split
takes a number of leaves doubly exponential in `r`.

## Credit

The reduction: Chalermsook, Laekhanukit and Nanongkai, arXiv 1408.0828, section 5.1.1. The
choice of the Hamming family and the exhibit at depth 145: a literature report (17 November
2026). The independence number: Kleitman 1966 (`AdapterSampleDiameter`).

## Not claimed

* No exact minimum and no upper machine for the family; the colouring bound may not be the
  minimum.
* Nothing about Alon's graphs (exponent `1 / 6` in the depth, which needs character sum
  estimates).
* No certificate format beyond splits is implemented.

Evidence: MACHINE-CHECKED; the ball sizes are evaluated by `decide` in the kernel.
-/

namespace Minerva.Transition.Adapter.Sample

open Finset

/-! ## The family -/

/-- The sample of the graph on words of length `3 r`, adjacent when the Hamming distance
exceeds `2 r`. Depth `6 r + 1`, leaves only. -/
def farSample (r : ℕ) : ProfileSample := cayleySample (3 * r) (far r)

/-! ## Words by their binary value -/

private theorem words_entry_testBit (j k : ℕ) : ((j >>> k) % 2 == 1) = j.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  cases h : j / 2 ^ k % 2 == 1 <;> simp_all

/-- A letter in front adds its value at the top bit. -/
private theorem cons_mem_words_succ {n : ℕ} {y : List Bool} (b : Bool) (hy : y ∈ words n) :
    b :: y ∈ words (n + 1) := by
  simp only [words, List.mem_map, List.mem_range] at hy ⊢
  obtain ⟨j, hj, rfl⟩ := hy
  refine ⟨(if b then 2 ^ n else 0) + j, ?_, ?_⟩
  · rw [pow_succ]
    split <;> omega
  · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp only [words_entry_testBit, Nat.add_sub_cancel, Nat.sub_zero]
      cases b
      · simp [Nat.testBit_lt_two_pow hj]
      · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj]
    · apply List.map_congr_left
      intro m hm
      rw [List.mem_range] at hm
      simp only [Function.comp, words_entry_testBit]
      rw [show n + 1 - 1 - (m + 1) = n - 1 - m by omega]
      cases b
      · simp
      · simp [Nat.testBit_two_pow_add_gt (show n - 1 - m < n by omega)]

/-- Every word of length `n` is in `words n`. -/
private theorem mem_words_length (x : List Bool) : x ∈ words x.length := by
  induction x with
  | nil => simp [words]
  | cons b y ih => exact cons_mem_words_succ b ih

/-! ## The bound is exactly 2 for `r > 0` -/

theorem farSample_sepBound (r : ℕ) : SepBound (2 * (3 * r) + 1) (farSample r) 2 :=
  sepBound_two (3 * r) (far r) fun a b c ha hb hc hab hbc hac =>
    far_triangle r a b c ha hb hc hab hbc hac

/-- The label of a code word `u ++ true :: w`. -/
private theorem farCode_label (k : ℕ) (S : List Bool → Bool) (u w : List Bool)
    (hu : u.length = k) (hw : w.length = k) :
    cayleySample k S (u ++ true :: w) =
      if w.reverse = u then some true else if S (xorW u w.reverse) then some false else none := by
  subst hu
  have hd : (u ++ true :: w).drop (u.length + 1) = w := by
    rw [← List.drop_drop, List.drop_left]
    rfl
  simp [cayleySample, hw, hd, List.take_left']
  omega

theorem farSample_sep (r : ℕ) (hr : 0 < r) :
    sampleSep (2 * (3 * r) + 1) (farSample r) (List.replicate (3 * r) false)
      (List.replicate (3 * r) true) = true := by
  have hx : true :: List.replicate (3 * r) false ∈ words (3 * r + 1) := by
    simpa using mem_words_length (true :: List.replicate (3 * r) false)
  have h1 : farSample r (List.replicate (3 * r) false ++ true :: List.replicate (3 * r) false) =
      some true := by
    rw [farSample, farCode_label _ _ _ _ (by simp) (by simp)]
    simp
  have h2 : farSample r (List.replicate (3 * r) true ++ true :: List.replicate (3 * r) false) =
      some false := by
    rw [farSample, farCode_label _ _ _ _ (by simp) (by simp)]
    have hne : (List.replicate (3 * r) false).reverse ≠ List.replicate (3 * r) true := by
      rw [List.reverse_replicate]
      intro he
      have := congrArg List.head? he
      rw [List.head?_replicate, List.head?_replicate, if_neg (by omega)] at this
      simp at this
    have hxor : xorW (List.replicate (3 * r) true) (List.replicate (3 * r) false).reverse =
        List.replicate (3 * r) true := by
      rw [List.reverse_replicate, xorW, List.zipWith_replicate]
      simp
    have hfar : far r (List.replicate (3 * r) true) = true := by
      simp only [far, weight, List.count_replicate_self, decide_eq_true_eq]
      omega
    rw [if_neg hne, hxor, hfar]
    rfl
  simp only [sampleSep, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨3 * r + 1, by omega, by simp; omega, _, hx, ?_⟩
  rw [h1, h2]
  rfl

/-! ## The gap -/

private theorem weight_xorW_self_zero (u : List Bool) : weight (xorW u u) = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih => simpa [weight, xorW] using ih

private theorem ball_72_24 : ball 72 24 = 14898658509375976024 := by
  simp only [ball, sum_range_succ, sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
  decide

/-- `27 ^ r * (12 r + 4) < 32 ^ r` from `r = 36`. -/
private theorem tight_gap_arith (r : ℕ) (hr : 36 ≤ r) : 27 ^ r * (12 * r + 4) < 32 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    calc 27 ^ (n + 1) * (12 * (n + 1) + 4)
        = 27 ^ n * (27 * (12 * n + 16)) := by ring
      _ ≤ 27 ^ n * (32 * (12 * n + 4)) := Nat.mul_le_mul_left _ (by omega)
      _ = 32 * (27 ^ n * (12 * n + 4)) := by ring
      _ < 32 * 32 ^ n := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 32 ^ (n + 1) := by ring

/-- The twelve cases `24 ≤ r < 36`. -/
private theorem tight_gap_small (r : ℕ) (h1 : 24 ≤ r) (h2 : r < 36) :
    ball (3 * r) r * (12 * r + 4) < 2 ^ (3 * r) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 30 ∨ r = 31 ∨ r = 32 ∨
        r = 33 ∨ r = 34 ∨ r = 35 := by omega
  all_goals
    simp only [ball, sum_range_succ, sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
    decide

section Gap

variable {Mem I : Type} [Fintype Mem] (T : Transducer Mem I Bool Unit Unit Bool Empty) (i : I)

theorem farSample_card (r : ℕ) (hT : Completes T i (2 * (3 * r) + 1) (farSample r)) :
    256 ^ r ≤ 243 ^ r * Fintype.card Mem ^ 2 := by
  have h4 : 0 < 4 ^ r := by positivity
  have hα : ∀ A : Finset (List Bool), (∀ u ∈ A, u.length = 3 * r) →
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → far r (xorW u v) = false) →
        A.card ≤ Nat.sqrt (243 ^ r / 4 ^ r) := by
    intro A hlen hind
    have hw : ∀ u ∈ A, ∀ v ∈ A, weight (xorW u v) ≤ 2 * r := by
      intro u hu v hv
      by_cases huv : u = v
      · subst huv
        rw [weight_xorW_self_zero]
        omega
      · simpa [far] using hind u hu v hv huv
    exact Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le h4).mpr (card_sq_le_of_far r A hlen hw))
  have h1 := pow_le_mul_card T i (3 * r) (far r) _ hα hT
  have h2 : Nat.sqrt (243 ^ r / 4 ^ r) ^ 2 * 4 ^ r ≤ 243 ^ r :=
    (Nat.le_div_iff_mul_le h4).mp (Nat.sqrt_le' _)
  have h8 : (2 : ℕ) ^ (3 * r) = 8 ^ r := by
    rw [pow_mul]
    norm_num
  calc 256 ^ r = (2 ^ (3 * r)) ^ 2 * 4 ^ r := by
        rw [h8, sq, ← mul_pow, ← mul_pow]
        norm_num
    _ ≤ (Nat.sqrt (243 ^ r / 4 ^ r) * Fintype.card Mem) ^ 2 * 4 ^ r :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 2)
    _ = (Nat.sqrt (243 ^ r / 4 ^ r) ^ 2 * 4 ^ r) * Fintype.card Mem ^ 2 := by ring
    _ ≤ 243 ^ r * Fintype.card Mem ^ 2 := Nat.mul_le_mul_right _ h2

set_option exponentiation.threshold 320 in
/-- `243 ^ r * (12 r + 4) ^ 2 < 256 ^ r` from `r = 320`; the base case by kernel arithmetic. -/
private theorem far_gap_arith (r : ℕ) (hr : 320 ≤ r) : 243 ^ r * (12 * r + 4) ^ 2 < 256 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have step : 243 * (12 * (n + 1) + 4) ^ 2 ≤ 256 * (12 * n + 4) ^ 2 := by nlinarith
    calc 243 ^ (n + 1) * (12 * (n + 1) + 4) ^ 2
        = 243 ^ n * (243 * (12 * (n + 1) + 4) ^ 2) := by ring
      _ ≤ 243 ^ n * (256 * (12 * n + 4) ^ 2) := Nat.mul_le_mul_left _ step
      _ = 256 * (243 ^ n * (12 * n + 4) ^ 2) := by ring
      _ < 256 * 256 ^ n := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 256 ^ (n + 1) := by ring

theorem farSample_gap (r : ℕ) (hr : 320 ≤ r)
    (hT : Completes T i (2 * (3 * r) + 1) (farSample r)) :
    2 * (2 * (3 * r) + 2) < Fintype.card Mem := by
  have hc := farSample_card T i r hT
  by_contra hle
  have h1 : Fintype.card Mem ^ 2 ≤ (12 * r + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 := Nat.mul_le_mul_left (243 ^ r) h1
  exact absurd (lt_of_le_of_lt (hc.trans h3) (far_gap_arith r hr)) (lt_irrefl _)

theorem farSample_card_ball (r : ℕ) (hr : 0 < r)
    (hT : Completes T i (2 * (3 * r) + 1) (farSample r)) :
    2 ^ (3 * r) ≤ ball (3 * r) r * Fintype.card Mem := by
  refine pow_le_mul_card T i (3 * r) (far r) _ (fun A hlen hind => ?_) hT
  refine card_le_ball_of_far r hr A hlen fun u hu v hv => ?_
  by_cases huv : u = v
  · subst huv
    rw [weight_xorW_self_zero]
    omega
  · simpa [far] using hind u hu v hv huv

theorem farSample_card_tight (r : ℕ)
    (hT : Completes T i (2 * (3 * r) + 1) (farSample r)) :
    32 ^ r ≤ 27 ^ r * Fintype.card Mem := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : 0 < Fintype.card Mem := Fintype.card_pos_iff.mpr ⟨T.init i⟩
    rw [pow_zero, pow_zero, one_mul]
    exact this
  · have h1 := farSample_card_ball T i r hr hT
    have h8 : (2 : ℕ) ^ (3 * r) = 8 ^ r := by rw [pow_mul]; norm_num
    rw [h8] at h1
    have h2 := ball_mul_le r
    calc 32 ^ r = 8 ^ r * 4 ^ r := by rw [← mul_pow]; norm_num
      _ ≤ ball (3 * r) r * Fintype.card Mem * 4 ^ r := Nat.mul_le_mul_right _ h1
      _ = ball (3 * r) r * 4 ^ r * Fintype.card Mem := by ring
      _ ≤ 27 ^ r * Fintype.card Mem := Nat.mul_le_mul_right _ h2

theorem farSample_317 (hT : Completes T i 145 (farSample 24)) :
    317 ≤ Fintype.card Mem := by
  have h := farSample_card_ball T i 24 (by norm_num) hT
  rw [ball_72_24] at h
  by_contra hle
  have : 14898658509375976024 * Fintype.card Mem ≤ 14898658509375976024 * 316 :=
    Nat.mul_le_mul_left _ (by omega)
  have h72 : (2 : ℕ) ^ (3 * 24) = 4722366482869645213696 := by norm_num
  omega

theorem farSample_gap_tight (r : ℕ) (hr : 24 ≤ r)
    (hT : Completes T i (2 * (3 * r) + 1) (farSample r)) :
    2 * (2 * (3 * r) + 2) < Fintype.card Mem := by
  by_contra hle
  have hn : Fintype.card Mem ≤ 12 * r + 4 := by omega
  by_cases h36 : 36 ≤ r
  · have h1 := farSample_card_tight T i r hT
    have h2 := Nat.mul_le_mul_left (27 ^ r) hn
    exact absurd (lt_of_le_of_lt (h1.trans h2) (tight_gap_arith r h36)) (lt_irrefl _)
  · have h1 := farSample_card_ball T i r (by omega) hT
    have h2 := Nat.mul_le_mul_left (ball (3 * r) r) hn
    exact absurd (lt_of_le_of_lt (h1.trans h2) (tight_gap_small r hr (by omega))) (lt_irrefl _)

end Gap

/-! ## Case splits on the family -/

theorem farSample_leaves (r k : ℕ) (t : SampleSplit)
    (h : t.check (2 * (3 * r) + 1) k (farSample r) = true) :
    2 ^ ((k - 2 + (2 * (3 * r) + 1)) / (2 * (3 * r) + 2)) ≤ t.leaves :=
  check_leaves _ k 2 t _ (farSample_sepBound r) h
open Filter Topology

/-- An exponential against a polynomial: `243 ^ r * ((6 r + 2) ^ c) ^ 2 < 256 ^ r` eventually. -/
private theorem poly_exp_gap (c : ℕ) :
    ∃ r₀ : ℕ, ∀ r, r₀ ≤ r → 243 ^ r * ((2 * (3 * r) + 2) ^ c) ^ 2 < 256 ^ r := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one (2 * c)
    (r := (243 / 256 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hpos : (0 : ℝ) < 1 / 64 ^ c := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hpos))
  refine ⟨max N 1, fun r hr => ?_⟩
  have h1 := hN r (le_of_max_le_left hr)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast le_of_max_le_right hr
  have hb : ((2 * (3 * (r : ℝ)) + 2) ^ c) ^ 2 ≤ 64 ^ c * (r : ℝ) ^ (2 * c) := by
    rw [← pow_mul, mul_comm c 2]
    calc (2 * (3 * (r : ℝ)) + 2) ^ (2 * c) ≤ (8 * r) ^ (2 * c) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 64 ^ c * (r : ℝ) ^ (2 * c) := by rw [mul_pow, pow_mul]; norm_num
  have h2 : 64 ^ c * ((r : ℝ) ^ (2 * c) * (243 / 256) ^ r) < 1 := by
    have h64 : (0 : ℝ) < 64 ^ c := by positivity
    calc 64 ^ c * ((r : ℝ) ^ (2 * c) * (243 / 256) ^ r) < 64 ^ c * (1 / 64 ^ c) :=
          mul_lt_mul_of_pos_left h1 h64
      _ = 1 := by field_simp
  have e : (243 / 256 : ℝ) ^ r * 256 ^ r = 243 ^ r := by rw [← mul_pow]; norm_num
  have key : (243 : ℝ) ^ r * ((2 * (3 * (r : ℝ)) + 2) ^ c) ^ 2 < 256 ^ r := by
    calc (243 : ℝ) ^ r * ((2 * (3 * (r : ℝ)) + 2) ^ c) ^ 2
        ≤ 243 ^ r * (64 ^ c * (r : ℝ) ^ (2 * c)) := by gcongr
      _ = (64 ^ c * ((r : ℝ) ^ (2 * c) * (243 / 256) ^ r)) * 256 ^ r := by rw [← e]; ring
      _ < 1 * 256 ^ r := by gcongr
      _ = 256 ^ r := one_mul _
  exact_mod_cast key

/-- The minimum of the family outgrows every power of the depth. -/
theorem farSample_superpoly (c : ℕ) :
    ∃ r₀ : ℕ, ∀ r, r₀ ≤ r → ∀ {Mem I : Type} [Fintype Mem]
      (T : Transducer Mem I Bool Unit Unit Bool Empty) (i : I),
      Completes T i (2 * (3 * r) + 1) (farSample r) →
        (2 * (3 * r) + 2) ^ c < Fintype.card Mem := by
  obtain ⟨r₀, h⟩ := poly_exp_gap c
  refine ⟨r₀, fun r hr => ?_⟩
  intro Mem I _ T i hT
  have hc := farSample_card T i r hT
  by_contra hle
  have h1 : Fintype.card Mem ^ 2 ≤ ((2 * (3 * r) + 2) ^ c) ^ 2 :=
    Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 2
  exact absurd (lt_of_le_of_lt (hc.trans (Nat.mul_le_mul_left _ h1)) (h r hr)) (lt_irrefl _)


end Minerva.Transition.Adapter.Sample

/-- info: 'Minerva.Transition.Adapter.Sample.farSample_sepBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.farSample_sepBound

/-- info: 'Minerva.Transition.Adapter.Sample.farSample_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.farSample_sep

/-- info: 'Minerva.Transition.Adapter.Sample.farSample_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.farSample_card

/-- info: 'Minerva.Transition.Adapter.Sample.farSample_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.farSample_gap

/-- info: 'Minerva.Transition.Adapter.Sample.farSample_card_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.farSample_card_ball

/-- info: 'Minerva.Transition.Adapter.Sample.farSample_card_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.farSample_card_tight

/-- info: 'Minerva.Transition.Adapter.Sample.farSample_317' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.farSample_317

/-- info: 'Minerva.Transition.Adapter.Sample.farSample_gap_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.farSample_gap_tight

/-- info: 'Minerva.Transition.Adapter.Sample.farSample_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.farSample_leaves

/-- info: 'Minerva.Transition.Adapter.Sample.farSample_superpoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.farSample_superpoly
