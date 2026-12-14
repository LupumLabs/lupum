import Minerva.Process.Deadlock.Token.Defs

/-!
# A clock, a token and one thread per counter: arithmetic of soundness

## The question

Which facts about the constants and the cells of `Defs` does the run argument of `Sound` use?

## What the module owns

* `six_le_time`, `time_tail`, `free_ne_time`: a rule time is at least 6, ends 6 before the
  tail, and is no free row nor one above a free row.
* `not_legalP_one`, `not_legalR_one`: in plane (C, P) the clock at 1 sees P at most at 2; in
  plane (C, R_a) a counter thread at 1 sees the clock at most at 1.
* `tokv`, `tokv_x`, `tokv_y`, `row_of_up`, `tokv_zero`, `tokv_target`: the band of P read off
  its cell in plane (C, P). A clock step on legal cells keeps it; a step of P raises it by at
  most one, and on a legal cell only from the first cell of a row.
* `labv`, `labv_x`, `labv_y`, `labv_le`, `labv_band`: the value of a counter read off a cell of
  plane (C, R_a). It does not fall along legal cells and is at most `n` once the clock moved.

## Proof

Private helpers: free rows are a period apart, no two free rows and no two rule times are one
apart, and a multiple of the stride plus an offset in `[2, U - 2]` fixes the multiple
(`mul_band`, `mul_win`); products stay atoms for `omega`.

## Non-claims

Cells only, no run; `Sound` supplies the legality hypotheses.
-/

namespace Minerva.Process.Deadlock.Token

namespace Sound

variable {k : ℕ} (n : ℕ)

private theorem stride_eq : stride n = 20 * n + 20 := by unfold stride top g; omega

private theorem period_eq : period n = 10 * n + 18 := by unfold period top g; omega

private theorem top_eq : top n = 10 * n := rfl

private theorem mul_le_of_le {P a b : ℕ} (h : a ≤ b) : a * P ≤ b * P :=
  Nat.mul_le_mul_right P h

private theorem mul_add_le_of_lt {P a b : ℕ} (h : a < b) : a * P + P ≤ b * P := by
  have := Nat.mul_le_mul_right P (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this
  exact this

private theorem free_lt {q q' : ℕ} (h : q < q') : free n q + period n ≤ free n q' := by
  unfold free
  have := mul_add_le_of_lt (P := period n) h
  omega

private theorem free_le {q q' : ℕ} (h : q ≤ q') : free n q ≤ free n q' := by
  unfold free
  have := mul_le_of_le (P := period n) h
  omega

private theorem time_cases {q s : ℕ} (hs : s ≤ 1) :
    time n q s = free n q + 4 ∨ time n q s = free n q + top n + 12 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
  · left; unfold time; omega
  · right; unfold time; omega

theorem six_le_time (q s : ℕ) : 6 ≤ time n q s := by unfold time free; omega

theorem time_tail {q s r : ℕ} (hq : q < r) (hs : s ≤ 1) : time n q s + 6 ≤ tailStart n r := by
  have h1 := free_lt n (Nat.lt_succ_self q)
  have h2 := free_le n (Nat.succ_le_of_lt hq)
  have h3 := period_eq n
  have h4 := top_eq n
  unfold tailStart
  rcases time_cases n (q := q) hs with h | h <;> omega

private theorem free_succ_ne (q q' : ℕ) : free n q + 1 ≠ free n q' := by
  intro h
  rcases Nat.lt_or_ge q q' with hlt | hge
  · have := free_lt n hlt
    have := period_eq n
    omega
  · have := free_le n hge
    omega

theorem free_ne_time {q q' s : ℕ} (hs : s ≤ 1) :
    free n q' ≠ time n q s ∧ free n q' + 1 ≠ time n q s := by
  have h2 := period_eq n
  have h3 := top_eq n
  rcases Nat.lt_or_ge q q' with hlt | hge
  · have := free_lt n hlt
    rcases time_cases n (q := q) hs with h | h <;> omega
  · have := free_le n hge
    rcases time_cases n (q := q) hs with h | h <;> omega

private theorem time_succ_ne {q q' s s' : ℕ} (hs : s ≤ 1) (hs' : s' ≤ 1) :
    time n q' s' + 1 ≠ time n q s := by
  have h2 := period_eq n
  have h3 := top_eq n
  rcases Nat.lt_trichotomy q q' with hlt | rfl | hgt
  · have := free_lt n hlt
    rcases time_cases n (q := q) hs with h | h <;>
      rcases time_cases n (q := q') hs' with h' | h' <;> omega
  · rcases time_cases n (q := q) hs with h | h <;>
      rcases time_cases n (q := q) hs' with h' | h' <;> omega
  · have := free_lt n hgt
    rcases time_cases n (q := q) hs with h | h <;>
      rcases time_cases n (q := q') hs' with h' | h' <;> omega

/-- A multiple of `U` plus an offset in `[2, U - 2]` is no multiple plus 0 or 1. -/
private theorem mul_band {U q j c : ℕ} (hc : 2 ≤ c) (hcU : c + 2 ≤ U)
    (h : q * U + c = j * U ∨ q * U + c = j * U + 1) : False := by
  rcases Nat.lt_or_ge q j with hlt | hge
  · have := mul_add_le_of_lt (P := U) hlt
    omega
  · have := mul_le_of_le (P := U) hge
    omega

/-- The multiple of `U` below an offset in `[2, U)`. -/
private theorem mul_win {U q q' c : ℕ} (hc : 2 ≤ c) (hcU : c < U) (h1 : q' * U ≤ q * U + c)
    (h2 : q * U + c ≤ q' * U + U + 1) : q' = q := by
  rcases Nat.lt_trichotomy q' q with hlt | heq | hgt
  · have := mul_add_le_of_lt (P := U) hlt
    omega
  · exact heq
  · have := mul_add_le_of_lt (P := U) hgt
    omega

variable {n} (r : ℕ)

theorem not_legalP_one {y : ℕ} (hy : 3 ≤ y) : ¬LegalP n r 1 y := by
  rintro (⟨j, -, hy', hj⟩ | ⟨q, -, s, -, hx, -, -⟩)
  · rcases hj with rfl | hj
    · rw [Nat.zero_mul] at hy'
      omega
    · have := six_le_time n (j - 1) 0
      omega
  · have := six_le_time n q s
    omega

theorem not_legalR_one {a x : ℕ} (hx : 2 ≤ x) : ¬LegalR n r k a x 1 := by
  unfold LegalR
  split_ifs with hT
  · rintro (⟨w, -, hw⟩ | ⟨q, -, -, hle, -⟩) <;> omega
  · rintro ⟨h1, -⟩
    have : 6 ≤ tailStart n r := by unfold tailStart free; omega
    omega

/-- The band of P read off its cell `(x, y)` in plane (C, P). -/
def tokv (n x y : ℕ) : ℕ := (y + stride n - 3 - x) / stride n

private theorem div_succ_cases (m U : ℕ) :
    (m + 1) / U = m / U ∨ ((m + 1) / U = m / U + 1 ∧ m + 1 = (m / U + 1) * U) := by
  have e := Nat.succ_div (a := m) (b := U)
  by_cases hd : U ∣ m + 1
  · rw [if_pos hd] at e
    refine Or.inr ⟨e, ?_⟩
    rw [← e]
    exact (Nat.div_mul_cancel hd).symm
  · rw [if_neg hd, Nat.add_zero] at e
    exact Or.inl e

/-- A clock step against P between legal cells keeps the band. -/
theorem tokv_x {x y : ℕ} (h0 : 0 < x → 0 < y → LegalP n r x y)
    (h1 : 0 < y → LegalP n r (x + 1) y) : tokv n (x + 1) y = tokv n x y := by
  have hU := stride_eq n
  unfold tokv
  rcases Nat.eq_zero_or_pos (y + stride n - 3 - x) with hm | hm
  · rw [hm, show y + stride n - 3 - (x + 1) = 0 by omega]
  · have e : y + stride n - 3 - x = (y + stride n - 3 - (x + 1)) + 1 := by omega
    rw [e]
    rcases div_succ_cases (y + stride n - 3 - (x + 1)) (stride n) with h | ⟨-, h⟩
    · exact h.symm
    · exfalso
      set c := (y + stride n - 3 - (x + 1)) / stride n with hc
      rw [Nat.succ_mul] at h
      have hy : y = x + 1 + c * stride n + 2 := by omega
      rcases h1 (by omega) with ⟨j, -, hj, -⟩ | ⟨q, -, s, hs, hxq, hlo, hhi⟩
      · exact mul_band (U := stride n) (q := c) (j := j) (c := 2) le_rfl (by omega) (by omega)
      · rw [Nat.succ_mul] at hhi
        have hq := mul_win (U := stride n) (q := c) (q' := q) (c := 2) le_rfl (by omega)
          (by omega) (by omega)
        subst hq
        have := six_le_time n c s
        rcases h0 (by omega) (by omega) with ⟨j, -, hj, -⟩ | ⟨q', -, s', hs', hxq', -, -⟩
        · exact mul_band (U := stride n) (q := c) (j := j) (c := 3) (by omega) (by omega)
            (by omega)
        · exact time_succ_ne n (q := c) (q' := q') hs hs' (by omega)

/-- A step of P against C raises the band by at most one, and then from offset `q U + 2`. -/
theorem tokv_y (x y : ℕ) : tokv n x (y + 1) = tokv n x y ∨
    (tokv n x (y + 1) = tokv n x y + 1 ∧ y + 1 = x + tokv n x y * stride n + 3) := by
  have hU := stride_eq n
  unfold tokv
  by_cases hxy : x ≤ y + stride n - 3
  · have e : y + 1 + stride n - 3 - x = (y + stride n - 3 - x) + 1 := by omega
    rw [e]
    rcases div_succ_cases (y + stride n - 3 - x) (stride n) with h | ⟨h, h'⟩
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      rw [Nat.succ_mul] at h'
      omega
  · left
    rw [show y + 1 + stride n - 3 - x = 0 by omega, show y + stride n - 3 - x = 0 by omega]

/-- A legal cell at offset `q U + 3` is on the row of a rule of check `q`. -/
theorem row_of_up {x y q : ℕ} (h : LegalP n r x y) (hy : y = x + q * stride n + 3) :
    q < r ∧ ∃ s, s ≤ 1 ∧ x = time n q s := by
  have hU := stride_eq n
  rcases h with ⟨j, -, hj, -⟩ | ⟨q', hq', s, hs, hx, hlo, hhi⟩
  · exact (mul_band (U := stride n) (q := q) (j := j) (c := 3) (by omega) (by omega)
      (by omega)).elim
  · rw [Nat.succ_mul] at hhi
    have := mul_win (U := stride n) (q := q) (q' := q') (c := 3) (by omega) (by omega) (by omega)
      (by omega)
    subst this
    exact ⟨hq', s, hs, hx⟩

variable (n)

theorem tokv_zero : tokv n 0 0 = 0 := by
  unfold tokv
  exact Nat.div_eq_of_lt (by have := stride_eq n; omega)

theorem tokv_target : tokv n (meet n r) (wallP n r) = r := by
  have hU := stride_eq n
  unfold tokv wallP
  rw [show meet n r + r * stride n + stride n - 3 - meet n r = (stride n - 3) + r * stride n by
    omega, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]

variable {n}

/-- The value of a counter read off its cell `(x, y)` in plane (C, R_a). -/
def labv (n r x y : ℕ) : ℕ := if x < tailStart n r then (y + 1 - x) / g else n

theorem labv_y (x y : ℕ) : labv n r x y ≤ labv n r x (y + 1) := by
  unfold labv
  split_ifs
  · exact Nat.div_le_div_right (by omega)
  · exact le_rfl

private theorem div_le_of_legal {a x y : ℕ} (hT : x < tailStart n r) (h : LegalR n r k a x y) :
    (y + 1 - x) / g ≤ n := by
  unfold LegalR at h
  rw [if_pos hT] at h
  rcases h with ⟨w, hw, hb⟩ | ⟨q, -, -, -, hle⟩
  · simp only [g] at hb ⊢
    omega
  · simp only [top, g] at hle ⊢
    omega

theorem labv_le {a x y : ℕ} (hx : 0 < x) (h : 0 < y → LegalR n r k a x y) :
    labv n r x y ≤ n := by
  unfold labv
  split_ifs with hT
  · rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp only [g]
      omega
    · exact div_le_of_legal r hT (h hy)
  · exact le_rfl

theorem labv_band {x y w : ℕ} (hT : x < tailStart n r) (h : y = x + g * w ∨ y = x + g * w + 1) :
    labv n r x y = w := by
  unfold labv
  rw [if_pos hT]
  simp only [g] at h ⊢
  omega

/-- A clock step against a counter thread between legal cells does not lower the value. -/
theorem labv_x {a x y : ℕ} (h0 : 0 < x → 0 < y → LegalR n r k a x y)
    (h1 : 0 < y → LegalR n r k a (x + 1) y) : labv n r x y ≤ labv n r (x + 1) y := by
  unfold labv
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · split_ifs <;> (try simp only [g]) <;> omega
  · by_cases hT : x + 1 < tailStart n r
    · rw [if_pos (by omega), if_pos hT]
      have l1 := h1 hy
      unfold LegalR at l1
      rw [if_pos hT] at l1
      rcases l1 with ⟨w, -, hb⟩ | ⟨q, -, hxq, -, -⟩
      · simp only [g] at hb ⊢
        omega
      · have hx : 0 < x := by
          have : 2 ≤ free n q := by unfold free; omega
          omega
        have l0 := h0 hx hy
        unfold LegalR at l0
        rw [if_pos (by omega)] at l0
        rcases l0 with ⟨w, -, hb⟩ | ⟨q', -, hxq', -, -⟩
        · simp only [g] at hb ⊢
          omega
        · exact (free_succ_ne n q' q (by omega)).elim
    · rw [if_neg hT]
      by_cases hT' : x < tailStart n r
      · rw [if_pos hT']
        have : 6 ≤ tailStart n r := by unfold tailStart free; omega
        exact div_le_of_legal r hT' (h0 (by omega) hy)
      · rw [if_neg hT']

end Sound

end Minerva.Process.Deadlock.Token

/-- info: 'Minerva.Process.Deadlock.Token.Sound.six_le_time' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.six_le_time

/-- info: 'Minerva.Process.Deadlock.Token.Sound.time_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.time_tail

/-- info: 'Minerva.Process.Deadlock.Token.Sound.free_ne_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.free_ne_time

/-- info: 'Minerva.Process.Deadlock.Token.Sound.not_legalP_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.not_legalP_one

/-- info: 'Minerva.Process.Deadlock.Token.Sound.not_legalR_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.not_legalR_one

/-- info: 'Minerva.Process.Deadlock.Token.Sound.tokv_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.tokv_x

/-- info: 'Minerva.Process.Deadlock.Token.Sound.tokv_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.tokv_y

/-- info: 'Minerva.Process.Deadlock.Token.Sound.row_of_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.row_of_up

/-- info: 'Minerva.Process.Deadlock.Token.Sound.tokv_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.tokv_zero

/-- info: 'Minerva.Process.Deadlock.Token.Sound.tokv_target' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.tokv_target

/-- info: 'Minerva.Process.Deadlock.Token.Sound.labv_y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.labv_y

/-- info: 'Minerva.Process.Deadlock.Token.Sound.labv_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.labv_le

/-- info: 'Minerva.Process.Deadlock.Token.Sound.labv_band' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.labv_band

/-- info: 'Minerva.Process.Deadlock.Token.Sound.labv_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Sound.labv_x
