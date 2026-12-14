import Lupum.Order.StraightLine
import MinervaOrder.CanonicalWordsRepetition

/-!
# No small canonical straight-line program for least chip-firing words

 slice K5, Theorem N1 (report `R:111-148`). Fix `m`. Three active vertices `a < b < h`
(`0 < 1 < 2` in `Fin 3`) and a sink. Edges `a - h` and `b - h`; `m - 1` sink edges at `a` and
`m` at `b`. Thresholds are the degrees `m`, `m + 1`, `2`. Put `P = m (m + 1)` and `H = 2 P`.
The start has `2 H` chips at `h`; the target score is `(2 (m + 1), 2 m, H)`.

* The machine is the landed `chipStep` on configurations `Fin 3 → ℕ`, so the language is
  `ofMachine (chip_commutingDiamond ...)` (`crtLang`). Sink edges are not letters: they are the
  part of the threshold that `out` does not return.
* `GreedyRun` is the capped greedy test without the quota clause: at every position of the word
  no smaller letter is enabled. `multiCanon_eq_of_greedyRun`: a greedy run of score `σ` is
  `multiCanon σ`. It uses only `multi_canon_lex` and determinism.
* `crt_star_multiCanon_eq` (block formula, `R:121`): for `0 < m`, `multiCanon` of the target
  is `B(1) B(2) ... B(H)`, where `B(t)` is `h`, then `a` when `m ∣ t`, then `b` when
  `m + 1 ∣ t`. The proof runs the configuration `(t mod m, t mod (m + 1), 2 H - 2 t +
  ⌊t / m⌋ + ⌊t / (m + 1)⌋)` after `t` blocks. In this family no quota is ever reached
  before the end, so the greedy test needs no quota clause.
* `crt_card_factors` (`R:140-142`): for `3 ≤ m`, the word has at least `m (m + 1)` distinct
  factors of length `3 (m + 1) + 1`, one at the `h` of each of the first `P` blocks. The count
  of `h` letters before the first `a` gives the block index modulo `m`; before the first `b`,
  modulo `m + 1`.
* `crt_star_canon_factor_lower_bound` (`R:144`): for `3 ≤ m`, every straight-line program
  whose expansion is the canonical word has at least `m / 3` concatenation rules, in the form
  `m ≤ 3 * concatCount G`. The input has `O(log m)` bits, so no universal producer of
  polynomial-size canonical programs exists.

The report states `m ≥ 4`; the proofs need only `0 < m` and `3 ≤ m`.

Non-claims. No arithmetic query algorithm (`R:150-161`), no simple-graph variant
(`R:169-171`), no order variant, no general capped-greedy characterization of `multiCanon`
(slice K1), no complexity statement.
-/

namespace Minerva.Order.ChipStraightLineLowerBound

open MinervaOrder.CanonicalWordsRepetition Lupum.Order.StraightLine

/-! ## Greedy runs are canonical -/

section Greedy

variable {α Q : Type*} [LinearOrder α] (δ : Q → α → Option Q)

/-- A greedy run from state `s`: every letter is enabled, and no smaller letter is enabled at
its position. -/
def GreedyRun : Q → List α → Prop
  | _, [] => True
  | s, y :: W => (∀ x < y, δ s x = none) ∧ ∃ s', δ s y = some s' ∧ GreedyRun s' W

variable {δ}

theorem GreedyRun.run : ∀ {s : Q} {W : List α}, GreedyRun δ s W → ∃ s', runFrom δ s W = some s'
  | s, [], _ => ⟨s, rfl⟩
  | _, _ :: _, ⟨_, s', hs, hW⟩ => by
    obtain ⟨t, ht⟩ := GreedyRun.run hW
    exact ⟨t, by simp only [runFrom, hs, Option.bind_some]; exact ht⟩

/-- **No runnable permutation is smaller.** A runnable word with the letters of a greedy run is
not lexicographically below it. -/
theorem not_lex_of_greedyRun : ∀ {s : Q} (W w : List α), GreedyRun δ s W →
    (∃ s', runFrom δ s w = some s') → w.Perm W → ¬List.Lex (· < ·) w W
  | _, [], w, _, _, hp, hl => by
    rw [List.perm_nil.mp hp] at hl
    exact List.not_lex_nil hl
  | _, _ :: _, [], _, _, hp, _ => absurd hp (by simp)
  | s, y :: W, x :: w, ⟨hlt, s', hs, hW⟩, ⟨t, ht⟩, hp, hl => by
    simp only [runFrom, Option.bind_eq_some_iff] at ht
    obtain ⟨sx, hsx, ht⟩ := ht
    rcases List.cons_lex_cons_iff.mp hl with h | ⟨rfl, h⟩
    · rw [hlt x h] at hsx
      cases hsx
    · rw [hs, Option.some.injEq] at hsx
      subst hsx
      exact not_lex_of_greedyRun W w hW ⟨t, ht⟩ ((List.perm_cons x).mp hp) h

variable [DecidableEq α] {q₀ : Q}

/-- **A greedy run is the canonical word of its score.** -/
theorem multiCanon_eq_of_greedyRun (h : CommutingDiamond δ q₀)
    [DecidablePred (lift (ofMachine h)).Feasible] {W : List α} {σ : α →₀ ℕ}
    (hg : GreedyRun δ q₀ W) (hs : score W = σ) : multiCanon (ofMachine h) σ = W := by
  have hW : (ofMachine h).legal W := hg.run
  have hA : Attainable (ofMachine h) σ := ⟨W, hW, hs⟩
  obtain ⟨hl, hsc⟩ := multiCanon_legal (ofMachine h) hA
  rcases multi_canon_lex (ofMachine h) hA hW hs with e | lt
  · exact e.symm
  · exact absurd lt (not_lex_of_greedyRun W _ hg hl
      (score_eq_iff_perm.mp (hsc.trans hs.symm)))

end Greedy

/-! ## The three-vertex family -/

section Family

variable (m : ℕ)

/-- Thresholds: `m` at `a`, `m + 1` at `b`, `2` at `h`. -/
def crtThreshold : Fin 3 → ℕ := ![m, m + 1, 2]

/-- Active edges: `a - h` and `b - h`, one each. -/
def crtOut : Fin 3 → Fin 3 → ℕ := ![![0, 0, 1], ![0, 0, 1], ![1, 1, 0]]

/-- The number of center firings, `H = 2 m (m + 1)`. -/
def crtHeight : ℕ := 2 * (m * (m + 1))

/-- The start: `2 H` chips at `h`. -/
def crtStart : Fin 3 → ℕ := ![0, 0, 2 * crtHeight m]

/-- The firing language of the family. -/
abbrev crtLang : MultiLanguage (Fin 3) :=
  ofMachine (chip_commutingDiamond (crtThreshold m) crtOut (crtStart m))

/-- The target score `(2 (m + 1), 2 m, H)`. -/
noncomputable def crtScore : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![2 * (m + 1), 2 * m, crtHeight m]

/-- The block `B(s)`: `h`, then `a` when `m ∣ s`, then `b` when `m + 1 ∣ s`. -/
def crtBlock (s : ℕ) : List (Fin 3) :=
  2 :: ((if s % m = 0 then [0] else []) ++ (if s % (m + 1) = 0 then [1] else []))

/-- The blocks `B(s) ... B(s + n - 1)`. -/
def crtBlocks : ℕ → ℕ → List (Fin 3)
  | _, 0 => []
  | s, n + 1 => crtBlock m s ++ crtBlocks (s + 1) n

/-- The block word `B(1) ... B(H)`. -/
def crtWord : List (Fin 3) := crtBlocks m 1 (crtHeight m)

/-- The configuration after `t` complete blocks. -/
def crtCfg (t : ℕ) : Fin 3 → ℕ :=
  ![t % m, t % (m + 1), 2 * crtHeight m - 2 * t + t / m + t / (m + 1)]

end Family

section Arith

theorem mod_succ_of_eq {k t : ℕ} (hk : 0 < k) (h : t % k + 1 = k) :
    (t + 1) % k = 0 ∧ (t + 1) / k = t / k + 1 := by
  have := (Nat.div_mod_unique (a := t + 1) (d := t / k + 1) (c := 0) hk).mpr
    ⟨by have := Nat.div_add_mod t k; rw [Nat.mul_add]; omega, hk⟩
  exact ⟨this.2, this.1⟩

theorem mod_succ_of_lt {k t : ℕ} (hk : 0 < k) (h : t % k + 1 < k) :
    (t + 1) % k = t % k + 1 ∧ (t + 1) / k = t / k := by
  have := (Nat.div_mod_unique (a := t + 1) (d := t / k) (c := t % k + 1) hk).mpr
    ⟨by have := Nat.div_add_mod t k; omega, h⟩
  exact ⟨this.2, this.1⟩

theorem div_succ {k t : ℕ} (hk : 0 < k) :
    (t + 1) / k = t / k + if (t + 1) % k = 0 then 1 else 0 := by
  have := Nat.mod_lt t hk
  rcases Nat.lt_or_ge (t % k + 1) k with h | h
  · obtain ⟨h1, h2⟩ := mod_succ_of_lt hk h
    rw [h1, h2, if_neg (by omega), Nat.add_zero]
  · obtain ⟨h1, h2⟩ := mod_succ_of_eq (t := t) hk (by omega)
    rw [h1, h2, if_pos rfl]

theorem exists_add_mod_eq_zero {k : ℕ} (hk : 0 < k) (s : ℕ) : ∃ j < k, (s + j) % k = 0 := by
  by_cases h : s % k = 0
  · exact ⟨0, hk, by simpa using h⟩
  · have hlt := Nat.mod_lt s hk
    refine ⟨k - s % k, by omega, ?_⟩
    have : s + (k - s % k) = k * (s / k + 1) := by
      have := Nat.div_add_mod s k
      rw [Nat.mul_add]
      omega
    rw [this, Nat.mul_mod_right]

end Arith

section Steps

variable {m : ℕ}

theorem fin3_lt_two : ∀ x : Fin 3, x < 2 → x = 0 ∨ x = 1 := by decide

theorem fin3_lt_one : ∀ x : Fin 3, x < 1 → x = 0 := by decide

theorem fin3_not_lt_zero : ∀ x : Fin 3, ¬x < 0 := by decide

theorem run_h (x y z : ℕ) (hz : 2 ≤ z) :
    chipStep (crtThreshold m) crtOut ![x, y, z] 2 = some ![x + 1, y + 1, z - 2] := by
  unfold chipStep
  rw [if_pos (by simpa [crtThreshold] using hz)]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem run_a (x y z : ℕ) (hx : m ≤ x) :
    chipStep (crtThreshold m) crtOut ![x, y, z] 0 = some ![x - m, y, z + 1] := by
  unfold chipStep
  rw [if_pos (by simpa [crtThreshold] using hx)]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem run_b (x y z : ℕ) (hy : m + 1 ≤ y) :
    chipStep (crtThreshold m) crtOut ![x, y, z] 1 = some ![x, y - (m + 1), z + 1] := by
  unfold chipStep
  rw [if_pos (by simpa [crtThreshold] using hy)]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem stuck_a (x y z : ℕ) (hx : x < m) :
    chipStep (crtThreshold m) crtOut ![x, y, z] 0 = none := by
  unfold chipStep
  rw [if_neg (by simpa [crtThreshold] using hx)]

theorem stuck_b (x y z : ℕ) (hy : y < m + 1) :
    chipStep (crtThreshold m) crtOut ![x, y, z] 1 = none := by
  unfold chipStep
  rw [if_neg (by simpa [crtThreshold] using hy)]

/-- **One block.** From the configuration after `t < H` blocks, the block `B(t + 1)` is a
greedy run to the configuration after `t + 1` blocks. -/
theorem greedyRun_block (hm : 0 < m) {t : ℕ} (ht : t < crtHeight m) {rest : List (Fin 3)}
    (hr : GreedyRun (chipStep (crtThreshold m) crtOut) (crtCfg m (t + 1)) rest) :
    GreedyRun (chipStep (crtThreshold m) crtOut) (crtCfg m t) (crtBlock m (t + 1) ++ rest) := by
  have ha := Nat.mod_lt t hm
  have hb := Nat.mod_lt t (show 0 < m + 1 by omega)
  have hf := Nat.zero_le (t / m)
  have hg := Nat.zero_le (t / (m + 1))
  have hz : 2 ≤ 2 * crtHeight m - 2 * t + t / m + t / (m + 1) := by omega
  have hcfg : ∀ x y z : ℕ, x = (t + 1) % m → y = (t + 1) % (m + 1) →
      z = 2 * crtHeight m - 2 * (t + 1) + (t + 1) / m + (t + 1) / (m + 1) →
      GreedyRun (chipStep (crtThreshold m) crtOut) ![x, y, z] rest := by
    rintro x y z rfl rfl rfl
    exact hr
  have e : crtCfg m t = ![t % m, t % (m + 1), 2 * crtHeight m - 2 * t + t / m + t / (m + 1)] :=
    rfl
  rw [e]
  have gh : ∀ x < (2 : Fin 3), chipStep (crtThreshold m) crtOut
      ![t % m, t % (m + 1), 2 * crtHeight m - 2 * t + t / m + t / (m + 1)] x = none := by
    intro x hx
    rcases fin3_lt_two x hx with rfl | rfl
    · exact stuck_a _ _ _ ha
    · exact stuck_b _ _ _ hb
  rcases Nat.lt_or_ge (t % m + 1) m with hA | hA <;>
    rcases Nat.lt_or_ge (t % (m + 1) + 1) (m + 1) with hB | hB
  · obtain ⟨a1, a2⟩ := mod_succ_of_lt hm hA
    obtain ⟨b1, b2⟩ := mod_succ_of_lt (show 0 < m + 1 by omega) hB
    rw [crtBlock, if_neg (by omega), if_neg (by omega)]
    refine ⟨gh, _, run_h _ _ _ hz, hcfg _ _ _ (by omega) (by omega) (by omega)⟩
  · obtain ⟨a1, a2⟩ := mod_succ_of_lt hm hA
    obtain ⟨b1, b2⟩ := mod_succ_of_eq (t := t) (show 0 < m + 1 by omega) (by omega)
    rw [crtBlock, if_neg (by omega), if_pos b1]
    refine ⟨gh, _, run_h _ _ _ hz, fun x hx => ?_, _, run_b _ _ _ (by omega),
      hcfg _ _ _ (by omega) (by omega) (by omega)⟩
    rw [fin3_lt_one x hx]
    exact stuck_a _ _ _ hA
  · obtain ⟨a1, a2⟩ := mod_succ_of_eq (t := t) hm (by omega)
    obtain ⟨b1, b2⟩ := mod_succ_of_lt (show 0 < m + 1 by omega) hB
    rw [crtBlock, if_pos a1, if_neg (by omega)]
    refine ⟨gh, _, run_h _ _ _ hz, fun x hx => absurd hx (fin3_not_lt_zero x), _,
      run_a _ _ _ (by omega), hcfg _ _ _ (by omega) (by omega) (by omega)⟩
  · obtain ⟨a1, a2⟩ := mod_succ_of_eq (t := t) hm (by omega)
    obtain ⟨b1, b2⟩ := mod_succ_of_eq (t := t) (show 0 < m + 1 by omega) (by omega)
    rw [crtBlock, if_pos a1, if_pos b1]
    refine ⟨gh, _, run_h _ _ _ hz, fun x hx => absurd hx (fin3_not_lt_zero x), _,
      run_a _ _ _ (by omega), fun x hx => ?_, _, run_b _ _ _ (by omega),
      hcfg _ _ _ (by omega) (by omega) (by omega)⟩
    rw [fin3_lt_one x hx]
    exact stuck_a _ _ _ (by omega)

theorem greedyRun_blocks (hm : 0 < m) :
    ∀ (n t : ℕ), t + n ≤ crtHeight m →
      GreedyRun (chipStep (crtThreshold m) crtOut) (crtCfg m t) (crtBlocks m (t + 1) n)
  | 0, _, _ => trivial
  | n + 1, t, h => by
    rw [crtBlocks]
    exact greedyRun_block hm (by omega) (greedyRun_blocks hm n (t + 1) (by omega))

theorem crtCfg_zero : crtCfg m 0 = crtStart m := by
  funext x
  fin_cases x <;> simp [crtCfg, crtStart]

/-- The block word is a greedy run from the start. -/
theorem greedyRun_crtWord (hm : 0 < m) :
    GreedyRun (chipStep (crtThreshold m) crtOut) (crtStart m) (crtWord m) := by
  rw [← crtCfg_zero]
  exact greedyRun_blocks hm _ 0 (by omega)

end Steps

/-! ## Counts and the block formula -/

section Counts

variable {m : ℕ}

theorem crtBlocks_add : ∀ (s n k : ℕ),
    crtBlocks m s (n + k) = crtBlocks m s n ++ crtBlocks m (s + n) k
  | s, 0, k => by simp [crtBlocks]
  | s, n + 1, k => by
    rw [Nat.add_right_comm, crtBlocks, crtBlocks, crtBlocks_add (s + 1) n k, List.append_assoc,
      show s + 1 + n = s + (n + 1) by omega]

theorem crtBlocks_succ (s n : ℕ) :
    crtBlocks m s (n + 1) = crtBlocks m s n ++ crtBlock m (s + n) := by
  rw [crtBlocks_add, crtBlocks, crtBlocks, List.append_nil]

theorem count_crtBlocks (hm : 0 < m) : ∀ n : ℕ,
    (crtBlocks m 1 n).count 0 = n / m ∧ (crtBlocks m 1 n).count 1 = n / (m + 1) ∧
      (crtBlocks m 1 n).count 2 = n
  | 0 => by simp [crtBlocks]
  | n + 1 => by
    obtain ⟨h0, h1, h2⟩ := count_crtBlocks hm n
    rw [crtBlocks_succ, List.count_append, List.count_append, List.count_append, h0, h1, h2,
      div_succ hm, div_succ (show 0 < m + 1 by omega), Nat.add_comm 1 n]
    refine ⟨?_, ?_, ?_⟩ <;> unfold crtBlock <;> split_ifs <;> simp

/-- The score of the block word is the target. -/
theorem score_crtWord (hm : 0 < m) : score (crtWord m) = crtScore m := by
  obtain ⟨h0, h1, h2⟩ := count_crtBlocks hm (crtHeight m)
  have e0 : crtHeight m / m = 2 * (m + 1) := by
    rw [crtHeight, show 2 * (m * (m + 1)) = m * (2 * (m + 1)) by ring,
      Nat.mul_div_cancel_left _ hm]
  have e1 : crtHeight m / (m + 1) = 2 * m := by
    rw [crtHeight, show 2 * (m * (m + 1)) = (m + 1) * (2 * m) by ring,
      Nat.mul_div_cancel_left _ (show 0 < m + 1 by omega)]
  ext x
  rw [score_apply]
  fin_cases x <;> simp [crtScore, crtWord, h0, h1, h2, e0, e1]

/-- **The block formula (N1, `R:121`).** For `0 < m`, the canonical word of the target score is
`B(1) B(2) ... B(H)`, for every decision procedure of the lift. -/
theorem crt_star_multiCanon_eq (hm : 0 < m) [DecidablePred (lift (crtLang m)).Feasible] :
    multiCanon (crtLang m) (crtScore m) = crtWord m :=
  multiCanon_eq_of_greedyRun _ (greedyRun_crtWord hm) (score_crtWord hm)

end Counts

/-! ## Distinct factors -/

section FactorCount

variable {m : ℕ}

/-- The number of `h` letters before the first copy of `x`. -/
def hBefore (x : Fin 3) (f : List (Fin 3)) : ℕ :=
  (f.takeWhile fun y => decide (y ≠ x)).count 2

theorem length_crtBlocks : ∀ (s n : ℕ),
    n ≤ (crtBlocks m s n).length ∧ (crtBlocks m s n).length ≤ 3 * n
  | _, 0 => by simp [crtBlocks]
  | s, n + 1 => by
    obtain ⟨h1, h2⟩ := length_crtBlocks (s + 1) n
    rw [crtBlocks, List.length_append]
    unfold crtBlock
    split_ifs <;> simp <;> omega

/-- **The first `a`.** If `s + j` is the first multiple of `m` from `s` on and `j < n`, then
`j + 1` letters `h` precede the first `a`. -/
theorem hBefore_a : ∀ (j s n : ℕ) (rest : List (Fin 3)), (s + j) % m = 0 →
    (∀ i < j, (s + i) % m ≠ 0) → j < n → hBefore 0 (crtBlocks m s n ++ rest) = j + 1
  | _, _, 0, _, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | 0, s, n + 1, rest, hj, _, _ => by
    rw [crtBlocks, List.append_assoc, crtBlock, if_pos (by simpa using hj)]
    simp [hBefore]
  | j + 1, s, n + 1, rest, hj, hmin, hn => by
    have h0 : s % m ≠ 0 := by simpa using hmin 0 (Nat.succ_pos j)
    have ih := hBefore_a j (s + 1) n rest (by rw [← hj]; congr 1; omega)
      (fun i hi => by rw [show s + 1 + i = s + (i + 1) by omega]; exact hmin _ (by omega))
      (by omega)
    rw [crtBlocks, List.append_assoc, crtBlock, if_neg h0]
    unfold hBefore at ih ⊢
    rw [List.takeWhile_append_of_pos (by split_ifs <;> simp), List.count_append, ih]
    split_ifs <;> simp <;> omega

/-- **The first `b`.** If `s + j` is the first multiple of `m + 1` from `s` on and `j < n`,
then `j + 1` letters `h` precede the first `b`. -/
theorem hBefore_b : ∀ (j s n : ℕ) (rest : List (Fin 3)), (s + j) % (m + 1) = 0 →
    (∀ i < j, (s + i) % (m + 1) ≠ 0) → j < n → hBefore 1 (crtBlocks m s n ++ rest) = j + 1
  | _, _, 0, _, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | 0, s, n + 1, rest, hj, _, _ => by
    rw [crtBlocks, List.append_assoc, crtBlock, if_pos (show s % (m + 1) = 0 by simpa using hj)]
    split_ifs <;> simp [hBefore]
  | j + 1, s, n + 1, rest, hj, hmin, hn => by
    have h0 : s % (m + 1) ≠ 0 := by simpa using hmin 0 (Nat.succ_pos j)
    have ih := hBefore_b j (s + 1) n rest (by rw [← hj]; congr 1; omega)
      (fun i hi => by rw [show s + 1 + i = s + (i + 1) by omega]; exact hmin _ (by omega))
      (by omega)
    rw [crtBlocks, List.append_assoc, crtBlock, if_neg h0]
    unfold hBefore at ih ⊢
    rw [List.takeWhile_append_of_pos (by split_ifs <;> simp), List.count_append, ih]
    split_ifs <;> simp <;> omega

theorem exists_first_mod {k : ℕ} (hk : 0 < k) (s : ℕ) :
    ∃ j < k, (s + j) % k = 0 ∧ ∀ i < j, (s + i) % k ≠ 0 := by
  have h := exists_add_mod_eq_zero hk s
  have h' : ∃ j, (s + j) % k = 0 := ⟨_, h.choose_spec.2⟩
  exact ⟨Nat.find h', lt_of_le_of_lt (Nat.find_min' h' h.choose_spec.2) h.choose_spec.1,
    Nat.find_spec h', fun i hi => Nat.find_min h' hi⟩

/-- The factor length `3 (m + 1) + 1`. -/
def crtLen (m : ℕ) : ℕ := 3 * (m + 1) + 1

/-- The length-`crtLen m` factor of the block word that starts at the `h` of block `d + 1`. -/
def crtFactor (m d : ℕ) : List (Fin 3) :=
  ((crtWord m).drop (crtBlocks m 1 d).length).take (crtLen m)

theorem crtWord_split {d : ℕ} (hd : d ≤ crtHeight m) :
    crtWord m = crtBlocks m 1 d ++ crtBlocks m (1 + d) (crtHeight m - d) := by
  rw [crtWord, ← crtBlocks_add, Nat.add_sub_cancel' hd]

theorem crtFactor_eq (hm : 0 < m) {d : ℕ} (hd : d < m * (m + 1)) :
    ∃ rest, crtFactor m d = crtBlocks m (1 + d) (m + 1) ++ rest := by
  have hP : m + 1 ≤ m * (m + 1) := Nat.le_mul_of_pos_left _ hm
  have hH : d + (m + 1) ≤ crtHeight m := by unfold crtHeight; omega
  unfold crtFactor
  rw [crtWord_split (d := d) (by omega), List.drop_left,
    show crtHeight m - d = (m + 1) + (crtHeight m - d - (m + 1)) by omega, crtBlocks_add,
    List.take_append, List.take_of_length_le]
  · exact ⟨_, rfl⟩
  · have := (length_crtBlocks (m := m) (1 + d) (m + 1)).2
    unfold crtLen
    omega

theorem crtFactor_mem (hm : 3 ≤ m) {d : ℕ} (hd : d < m * (m + 1)) :
    crtFactor m d ∈ factors (crtLen m) (crtWord m) := by
  refine mem_factors.mpr ⟨(crtBlocks m 1 d).length, ?_, rfl⟩
  have hH : d ≤ crtHeight m := by unfold crtHeight; omega
  rw [crtWord_split hH, List.length_append]
  have := (length_crtBlocks (m := m) (1 + d) (crtHeight m - d)).1
  have : crtLen m ≤ crtHeight m - d := by
    unfold crtLen crtHeight
    have : 3 * (m + 1) + m * (m + 1) ≤ 2 * (m * (m + 1)) := by nlinarith
    omega
  omega

theorem crtFactor_injOn (hm : 0 < m) :
    Set.InjOn (crtFactor m) (Finset.range (m * (m + 1)) : Set ℕ) := by
  intro d hd d' hd' he
  simp only [Finset.coe_range, Set.mem_Iio] at hd hd'
  have hk : 0 < m + 1 := by omega
  obtain ⟨r, hr⟩ := crtFactor_eq hm hd
  obtain ⟨r', hr'⟩ := crtFactor_eq hm hd'
  obtain ⟨ja, hja, ha, hma⟩ := exists_first_mod hm (1 + d)
  obtain ⟨ja', hja', ha', hma'⟩ := exists_first_mod hm (1 + d')
  obtain ⟨jb, hjb, hb, hmb⟩ := exists_first_mod hk (1 + d)
  obtain ⟨jb', hjb', hb', hmb'⟩ := exists_first_mod hk (1 + d')
  have ea := hBefore_a ja (1 + d) (m + 1) r ha hma (by omega)
  have ea' := hBefore_a ja' (1 + d') (m + 1) r' ha' hma' (by omega)
  have eb := hBefore_b jb (1 + d) (m + 1) r hb hmb hjb
  have eb' := hBefore_b jb' (1 + d') (m + 1) r' hb' hmb' hjb'
  rw [← hr, he, hr'] at ea eb
  have hja_eq : ja = ja' := by rw [ea'] at ea; omega
  have hjb_eq : jb = jb' := by rw [eb'] at eb; omega
  subst hja_eq hjb_eq
  have h1 : d ≡ d' [MOD m] := by
    have : 1 + d + ja ≡ 1 + d' + ja [MOD m] := ha.trans ha'.symm
    have := Nat.ModEq.add_right_cancel' ja this
    exact Nat.ModEq.add_left_cancel' 1 this
  have h2 : d ≡ d' [MOD m + 1] := by
    have : 1 + d + jb ≡ 1 + d' + jb [MOD m + 1] := hb.trans hb'.symm
    have := Nat.ModEq.add_right_cancel' jb this
    exact Nat.ModEq.add_left_cancel' 1 this
  have h3 := (Nat.modEq_and_modEq_iff_modEq_mul
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m))).mp ⟨h1, h2⟩
  unfold Nat.ModEq at h3
  rwa [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd'] at h3

/-- **Distinct factors (`R:140-142`).** For `3 ≤ m`, the block word has at least `m (m + 1)`
distinct factors of length `3 (m + 1) + 1`. -/
theorem crt_card_factors (hm : 3 ≤ m) :
    m * (m + 1) ≤ (factors (crtLen m) (crtWord m)).card := by
  have hsub : (Finset.range (m * (m + 1))).image (crtFactor m) ⊆
      factors (crtLen m) (crtWord m) := by
    intro u hu
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
    exact crtFactor_mem hm (Finset.mem_range.mp hd)
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn (crtFactor_injOn (by omega)), Finset.card_range] at this

end FactorCount

/-! ## The grammar lower bound -/

/-- **No small canonical straight-line program (N1, `R:144`).** For `3 ≤ m`, every
straight-line program whose expansion is the canonical word of the target score has at least
`m / 3` concatenation rules. -/
theorem crt_star_canon_factor_lower_bound {m : ℕ} (hm : 3 ≤ m)
    [DecidablePred (lift (crtLang m)).Feasible] :
    ∀ G : Program (Fin 3), expand G = multiCanon (crtLang m) (crtScore m) →
      m ≤ 3 * concatCount G := by
  intro G hG
  rw [crt_star_multiCanon_eq (by omega)] at hG
  have h1 := crt_card_factors hm
  have h2 := card_factors_le G (ℓ := crtLen m) (by unfold crtLen; omega)
  rw [hG] at h2
  have h3 : m * (m + 1) ≤ (3 * concatCount G) * (m + 1) := by
    have : concatCount G * (crtLen m - 1) = (3 * concatCount G) * (m + 1) := by
      unfold crtLen
      rw [Nat.add_sub_cancel]
      ring
    omega
  exact Nat.le_of_mul_le_mul_right h3 (by omega)

/-! ## Pins -/

/-- At `m = 4`: the block word has 58 letters and 29 distinct factors of length 16, of which
the proof uses 20. -/
theorem crt_pin_four :
    (crtWord 4).length = 58 ∧ (factors (crtLen 4) (crtWord 4)).card = 29 := by
  decide +kernel

/-- At `m = 5`: 82 letters and 41 distinct factors of length 19, of which the proof uses 30. -/
theorem crt_pin_five :
    (crtWord 5).length = 82 ∧ (factors (crtLen 5) (crtWord 5)).card = 41 := by
  decide +kernel

end Minerva.Order.ChipStraightLineLowerBound

/-! ## Axiom footprints -/

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.GreedyRun' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.GreedyRun

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.GreedyRun.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.GreedyRun.run

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.not_lex_of_greedyRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.not_lex_of_greedyRun

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.multiCanon_eq_of_greedyRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.multiCanon_eq_of_greedyRun

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crtThreshold' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crtThreshold

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crtOut' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crtOut

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crtHeight' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crtHeight

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crtStart' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crtStart

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crtLang' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crtLang

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crtScore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crtScore

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crtBlock' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crtBlock

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crtBlocks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crtBlocks

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crtWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crtWord

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crtCfg' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crtCfg

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.mod_succ_of_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.mod_succ_of_eq

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.mod_succ_of_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.mod_succ_of_lt

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.div_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.div_succ

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.exists_add_mod_eq_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.exists_add_mod_eq_zero

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.fin3_lt_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.fin3_lt_two

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.fin3_lt_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.fin3_lt_one

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.fin3_not_lt_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.fin3_not_lt_zero

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.run_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.run_h

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.run_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.run_a

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.run_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.run_b

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.stuck_a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.stuck_a

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.stuck_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.stuck_b

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.greedyRun_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.greedyRun_block

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.greedyRun_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.greedyRun_blocks

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crtCfg_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crtCfg_zero

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.greedyRun_crtWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.greedyRun_crtWord

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crtBlocks_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crtBlocks_add

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crtBlocks_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crtBlocks_succ

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.count_crtBlocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.count_crtBlocks

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.score_crtWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.score_crtWord

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crt_star_multiCanon_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crt_star_multiCanon_eq

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.hBefore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.hBefore

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.length_crtBlocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.length_crtBlocks

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.hBefore_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.hBefore_a

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.hBefore_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.hBefore_b

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.exists_first_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.exists_first_mod

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crtLen' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crtLen

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crtFactor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crtFactor

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crtWord_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crtWord_split

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crtFactor_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crtFactor_eq

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crtFactor_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crtFactor_mem

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crtFactor_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crtFactor_injOn

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crt_card_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crt_card_factors

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crt_star_canon_factor_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crt_star_canon_factor_lower_bound

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crt_pin_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crt_pin_four

/-- info: 'Minerva.Order.ChipStraightLineLowerBound.crt_pin_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipStraightLineLowerBound.crt_pin_five
