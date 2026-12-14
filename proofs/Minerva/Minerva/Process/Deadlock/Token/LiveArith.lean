import Minerva.Process.Deadlock.Token.Defs

/-!
# A clock, a token and one thread per counter: arithmetic of liveness

## The question

Which linear facts about the constants of `Defs` does the proof that a legal dead end is the
target use, and which combinations of hold families do they rule out?

## What the module owns

* `stride_eq` .. `wall_eq`: the constants unfolded, with `q * period n`, `q * stride n` as atoms.
* `mul_sep`, `mul_mono`, `tri`: separation of two indices.
* `time_cases`, `time_bounds`, `six_le_time`, `time_le_tail`, `time_zero_le`, `time_pred_le`:
  rule times.
* `col_inj`, `col_succ_ne`, `col_lt_wallP`, `eight_le_col`, `eight_le_wallP`, `row_lt_wall`: box
  columns are pairwise at least two apart and below the wall of P; box rows are below the wall.
* `HoldCP`, `HeldPC`, `HoldCR`, `HeldRC`, `HeldRP`: the hold families of the planes through C and
  of P holding a counter thread, as linear statements (`LiveCells` derives them from the cells).
* `band_above`, `hold_cp_box`, `hold_cp_wall`, `hold_cr_p`, `hold_cr_wall`, `hold_cr_one`,
  `held_pc_one`, `legalR_two`: the combinations the chase meets.

## Non-claims

Nothing about threads or positions; see `LiveShape`.
-/

namespace Minerva.Process.Deadlock.Token.Liveness

open Minerva.Process.Deadlock.Token

variable {n r : ℕ}

private theorem stride_eq (n : ℕ) : stride n = 20 * n + 20 := by unfold stride top g; omega

private theorem period_eq (n : ℕ) : period n = 10 * n + 18 := by unfold period top g; omega

theorem top_eq (n : ℕ) : top n = 10 * n := rfl

theorem g_mul (v : ℕ) : g * v = 10 * v := rfl

theorem free_eq (n q : ℕ) : free n q = 2 + q * period n := rfl

private theorem time_zero (n q : ℕ) : time n q 0 = 6 + q * period n := by unfold time free; omega

private theorem time_one (n q : ℕ) : time n q 1 = 10 * n + 14 + q * period n := by
  unfold time free top g; omega

private theorem col_eq (n q s : ℕ) : col n q s = time n q s + q * stride n + 2 := rfl

theorem tail_eq (n r : ℕ) : tailStart n r = 6 + r * period n := by unfold tailStart free; omega

theorem meet_eq (n r : ℕ) : meet n r = 8 + r * period n := by
  unfold meet tailStart free; omega

private theorem wallP_eq (n r : ℕ) : wallP n r = 8 + r * period n + r * stride n := by
  unfold wallP meet tailStart free; omega

theorem wall_eq (n r : ℕ) : wall n r = 10 * n + 11 + r * period n := by
  unfold wall meet tailStart free top g; omega

theorem mul_sep (X : ℕ) {a b : ℕ} (h : a < b) : a * X + X ≤ b * X := by
  have := Nat.mul_le_mul_right X (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this
  exact this

private theorem mul_mono (X : ℕ) {a b : ℕ} (h : a ≤ b) : a * X ≤ b * X := Nat.mul_le_mul_right X h

/-- Two indices are equal or separated by a period and a stride. -/
private theorem tri (n q q' : ℕ) :
    (q < q' ∧ q * period n + period n ≤ q' * period n ∧
        q * stride n + stride n ≤ q' * stride n) ∨ q = q' ∨
      (q' < q ∧ q' * period n + period n ≤ q * period n ∧
        q' * stride n + stride n ≤ q * stride n) := by
  rcases lt_trichotomy q q' with h | h | h
  · exact Or.inl ⟨h, mul_sep _ h, mul_sep _ h⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h, mul_sep _ h, mul_sep _ h⟩)

private theorem time_cases {q s : ℕ} (hs : s ≤ 1) :
    (s = 0 ∧ time n q s = 6 + q * period n) ∨
      (s = 1 ∧ time n q s = 10 * n + 14 + q * period n) := by
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · exact Or.inl ⟨rfl, time_zero n q⟩
  · exact Or.inr ⟨rfl, time_one n q⟩

private theorem time_bounds {q s : ℕ} (hs : s ≤ 1) :
    6 + q * period n ≤ time n q s ∧ time n q s ≤ 10 * n + 14 + q * period n := by
  rcases time_cases (n := n) (q := q) hs with ⟨-, e⟩ | ⟨-, e⟩ <;> omega

theorem six_le_time (q s : ℕ) : 6 ≤ time n q s := by unfold time free; omega

private theorem time_le_tail {q s : ℕ} (hq : q < r) (hs : s ≤ 1) :
    time n q s + 6 ≤ tailStart n r := by
  have := mul_sep (period n) hq
  have := period_eq n
  have := time_bounds (n := n) (q := q) hs
  have := tail_eq n r
  omega

theorem time_zero_le (q s : ℕ) : time n q 0 ≤ time n q s := by unfold time; omega

theorem time_pred_le (q s : ℕ) : time n (q - 1) 0 ≤ time n q s := by
  have := mul_mono (period n) (Nat.sub_le q 1)
  have := time_zero_le (n := n) q s
  have := time_zero n (q - 1)
  have := time_zero n q
  omega

/-- Columns determine the rule. -/
theorem col_inj {q q' s s' : ℕ} (hs : s ≤ 1) (hs' : s' ≤ 1) (h : col n q s = col n q' s') :
    q = q' ∧ s = s' := by
  have hp := period_eq n
  have hu := stride_eq n
  rw [col_eq, col_eq] at h
  have e := time_cases (n := n) (q := q) hs
  have e' := time_cases (n := n) (q := q') hs'
  rcases tri n q q' with ⟨h1, h2, h3⟩ | rfl | ⟨h1, h2, h3⟩
  · exfalso; omega
  · exact ⟨rfl, by omega⟩
  · exfalso; omega

/-- Columns are at least two apart. -/
theorem col_succ_ne {q q' s s' : ℕ} (hs : s ≤ 1) (hs' : s' ≤ 1) : col n q s + 1 ≠ col n q' s' := by
  intro h
  have hp := period_eq n
  have hu := stride_eq n
  rw [col_eq, col_eq] at h
  have e := time_cases (n := n) (q := q) hs
  have e' := time_cases (n := n) (q := q') hs'
  rcases tri n q q' with ⟨h1, h2, h3⟩ | rfl | ⟨h1, h2, h3⟩ <;> omega

theorem col_lt_wallP {q s : ℕ} (hq : q < r) (hs : s ≤ 1) : col n q s + 2 ≤ wallP n r := by
  have := time_le_tail (n := n) hq hs
  have := mul_sep (stride n) hq
  have := tail_eq n r
  rw [col_eq, wallP_eq]
  omega

theorem eight_le_col (q s : ℕ) : 8 ≤ col n q s := by
  have := six_le_time (n := n) q s
  rw [col_eq]
  omega

theorem eight_le_wallP (n r : ℕ) : 8 ≤ wallP n r := by rw [wallP_eq]; omega

/-- Box rows end below the wall of the counter threads. -/
theorem row_lt_wall {q s v : ℕ} (hq : q < r) (hs : s ≤ 1) (hv : v ≤ n) :
    time n q s + 10 * v + 5 ≤ wall n r := by
  have := mul_sep (period n) hq
  have := period_eq n
  have := time_bounds (n := n) (q := q) hs
  have := wall_eq n r
  omega

/-- C at `x > 0` held by P at `y`: band offset 0, or inside a row away from its first cells. -/
def HoldCP (n r x y : ℕ) : Prop :=
  (∃ j, j ≤ r ∧ y = x + j * stride n ∧ (j = 0 ∨ time n (j - 1) 0 ≤ x)) ∨
    (∃ q, q < r ∧ ∃ s, s ≤ 1 ∧ x = time n q s ∧ x + q * stride n ≤ y ∧
      y ≤ x + q * stride n + stride n ∧ y ≠ x + q * stride n + 2)

/-- P at `y` held by C at `c`: P at 0, or band offset 1. -/
def HeldPC (n r c y : ℕ) : Prop :=
  y = 0 ∨ ∃ j, j ≤ r ∧ y = c + j * stride n + 1 ∧ (j = 0 ∨ time n (j - 1) 0 ≤ c)

/-- C at `x` held by a counter thread at `y`: C at 0, band offset 0, a free row, the tail's
lower edge. -/
def HoldCR (n r x y : ℕ) : Prop :=
  (x = 0 ∧ y ≠ 1) ∨ (0 < x ∧ x + 1 < tailStart n r ∧ ∃ w, w ≤ n ∧ y = x + 10 * w) ∨
    (0 < x ∧ ∃ q, q < r ∧ x = free n q ∧ x ≤ y ∧ y ≤ x + 10 * n + 1) ∨
    (tailStart n r ≤ x ∧ y + 1 = x)

/-- Counter thread `a` at `y` held by C at `c`: at 0, band offset 1, the tail's upper edge. -/
def HeldRC (n r k a c y : ℕ) : Prop :=
  y = 0 ∨ (c < tailStart n r ∧ ∃ w, w ≤ n ∧ y = c + 10 * w + 1) ∨
    (tailStart n r ≤ c ∧ a = k ∧ y = c + 10 * n + 1)

/-- Counter thread `a` at `y` held by P at `x`: just under a box, or at 0 under the wall. -/
def HeldRP (n r a x y : ℕ) : Prop :=
  (∃ q, q < r ∧ ∃ s, s ≤ 1 ∧ ∃ v, v ≤ n ∧ x = col n q s ∧ y + 3 = time n q s + 10 * v) ∨
    (a = 0 ∧ x = wallP n r ∧ y = 0)

/-- `j > q`: a band `j` cell with `x` below rule `q`'s time plus a stride is not legal. -/
private theorem band_above {j q s x : ℕ} (hjq : q < j) (hs : s ≤ 1)
    (hjl : j = 0 ∨ time n (j - 1) 0 ≤ x)
    (hx : x + stride n ≤ time n q s + 1) : False := by
  have := mul_mono (period n) (show q ≤ j - 1 by omega)
  have := time_zero n (j - 1)
  have := time_bounds (n := n) (q := q) hs
  have := period_eq n
  have := stride_eq n
  omega

/-- C held by P whose counter is a box column, the guard held by C: impossible. -/
theorem hold_cp_box {k a x y q s v h : ℕ} (hc : HoldCP n r x y) (hq : q < r)
    (hs : s ≤ 1) (hy : y = col n q s) (hv : v ≤ n) (h1 : time n q s + 10 * v ≤ h + 2)
    (h2 : h ≤ time n q s + 10 * v + 2)
    (hr : HeldRC n r k a x h) : False := by
  have hp := period_eq n
  have hu := stride_eq n
  have ht := time_le_tail (n := n) hq hs
  have h6 := six_le_time (n := n) q s
  rw [col_eq] at hy
  have hr' : (x < tailStart n r ∧ ∃ w, w ≤ n ∧ h = x + 10 * w + 1) ∨
      (tailStart n r ≤ x ∧ h = x + 10 * n + 1) := by
    rcases hr with hr | hr | ⟨hT, -, e⟩
    · omega
    · exact Or.inl hr
    · exact Or.inr ⟨hT, e⟩
  rcases hc with ⟨j, hj, hyj, hjl⟩ | ⟨q', hq', s', hs', hx', hlo, hhi, hne⟩
  · rcases tri n j q with ⟨h3, h4, h5⟩ | rfl | ⟨h3, h4, h5⟩
    · rcases hr' with ⟨-, w, hw, e⟩ | ⟨-, e⟩ <;> omega
    · rcases hr' with ⟨-, w, hw, e⟩ | ⟨-, e⟩ <;> omega
    · exact band_above h3 hs hjl (by omega)
  · have ht' := time_le_tail (n := n) hq' hs'
    have e := time_cases (n := n) (q := q) hs
    have e' := time_cases (n := n) (q := q') hs'
    rcases tri n q q' with ⟨h3, h4, h5⟩ | rfl | ⟨h3, h4, h5⟩ <;>
      rcases hr' with ⟨-, w, hw, e''⟩ | ⟨-, e''⟩ <;> omega

/-- C held by P at the wall of P: C stands at `meet`. -/
theorem hold_cp_wall {x y : ℕ} (hc : HoldCP n r x y) (hy : y = wallP n r) (hx : x ≤ meet n r) :
    x = meet n r := by
  have hp := period_eq n
  have hu := stride_eq n
  rw [wallP_eq] at hy
  rw [meet_eq] at *
  rcases hc with ⟨j, hj, hyj, -⟩ | ⟨q, hq, s, hs, hx', hlo, hhi, -⟩
  · rcases Nat.lt_or_ge j r with h | h
    · have := mul_sep (stride n) h
      omega
    · have : j = r := by omega
      subst this
      omega
  · have := mul_sep (stride n) hq
    have := mul_sep (period n) hq
    have := time_bounds (n := n) (q := q) hs
    omega

/-- C held by counter thread `a`, `a` held by P, P held by C: impossible. `y` is the counter of
`a` against C, `hP` that of P. -/
theorem hold_cr_p {x y hP : ℕ} (hc : HoldCR n r x y) (hx : x ≤ meet n r)
    (hpc : HeldPC n r (x + 1) hP)
    (hrp : (∃ q, q < r ∧ ∃ s, s ≤ 1 ∧ ∃ v, v ≤ n ∧ hP = col n q s ∧ y + 2 = time n q s + 10 * v) ∨
      (hP = wallP n r ∧ y = 1)) : False := by
  have hp := period_eq n
  have hu := stride_eq n
  rcases hpc with h0 | ⟨j, hj, hPj, hjl⟩
  · rcases hrp with ⟨q, -, s, -, v, -, e, -⟩ | ⟨e, -⟩
    · have := eight_le_col (n := n) q s; omega
    · have := eight_le_wallP n r; omega
  rcases hrp with ⟨q, hq, s, hs, v, hv, e, hy⟩ | ⟨e, hy⟩
  · have ht := time_le_tail (n := n) hq hs
    have h6 := six_le_time (n := n) q s
    have tb := time_bounds (n := n) (q := q) hs
    have tl := tail_eq n r
    rw [col_eq] at e
    rcases tri n j q with ⟨h3, h4, h5⟩ | rfl | ⟨h3, h4, h5⟩
    · rcases hc with ⟨rfl, -⟩ | ⟨-, -, w, -, e'⟩ | ⟨-, q', -, -, h7, -⟩ | ⟨-, e'⟩ <;> omega
    · rcases hc with ⟨rfl, -⟩ | ⟨-, -, w, -, e'⟩ | ⟨-, q', hq', e', h7, -⟩ | ⟨h7, -⟩
      · omega
      · omega
      · rw [free_eq] at e'
        have e'' := time_cases (n := n) (q := j) hs
        rcases tri n j q' with ⟨h3, h4, h5⟩ | rfl | ⟨h3, h4, h5⟩ <;> omega
      · omega
    · exact band_above h3 hs hjl (by omega)
  · rw [wallP_eq] at e
    have hx1 : x = 1 := by
      rcases hc with ⟨-, h⟩ | ⟨-, -, w, -, e'⟩ | ⟨-, q', -, e', h7, -⟩ | ⟨h7, e'⟩
      · exact absurd hy h
      · omega
      · rw [free_eq] at e'; omega
      · rw [tail_eq] at h7; omega
    subst hx1
    have := meet_eq n r
    rcases Nat.lt_or_ge j r with h | h
    · have := mul_sep (stride n) h
      omega
    · have : j = r := by omega
      subst this
      omega

/-- C held by a counter thread standing at the wall: C at 0. -/
theorem hold_cr_wall {x : ℕ} (hc : HoldCR n r x (wall n r)) (hx : x ≤ meet n r) : x = 0 := by
  rw [wall_eq] at hc
  rw [meet_eq] at hx
  rcases hc with ⟨h, -⟩ | ⟨-, h1, w, hw, e⟩ | ⟨-, q, hq, e, -, h2⟩ | ⟨-, e⟩
  · exact h
  · rw [tail_eq] at h1; omega
  · have := mul_sep (period n) hq
    rw [free_eq] at e
    omega
  · omega

/-- C held by a counter thread whose counter against C is 1: C at 1. -/
theorem hold_cr_one {x : ℕ} (hc : HoldCR n r x 1) : x = 1 := by
  rcases hc with ⟨-, h⟩ | ⟨-, -, w, -, e⟩ | ⟨-, q, -, e, h, -⟩ | ⟨h, e⟩
  · exact absurd rfl h
  · omega
  · rw [free_eq] at e; omega
  · rw [tail_eq] at h; omega

/-- P held by C at 1 stands at most at 2. -/
theorem held_pc_one {y : ℕ} (h : HeldPC n r 1 y) : y ≤ 2 := by
  rcases h with h | ⟨j, -, e, hj⟩
  · omega
  · rcases hj with rfl | hj
    · simp at e; omega
    · have := six_le_time (n := n) (j - 1) 0
      omega

/-- A legal cell of a plane (C, counter thread) with the clock at 2 is low. -/
theorem legalR_two {k a y : ℕ} (h : LegalR n r k a 2 y) : y ≤ 10 * n + 3 := by
  unfold LegalR at h
  rw [tail_eq] at h
  rw [if_pos (by omega)] at h
  rcases h with ⟨w, hw, e | e⟩ | ⟨q, -, -, -, h⟩
  · rw [g_mul] at e; omega
  · rw [g_mul] at e; omega
  · rw [top_eq] at h; omega

end Minerva.Process.Deadlock.Token.Liveness

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.top_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.top_eq

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.g_mul' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.g_mul

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.free_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.free_eq

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.tail_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.tail_eq

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.meet_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.meet_eq

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.wall_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.wall_eq

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.mul_sep' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.mul_sep

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.six_le_time' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.six_le_time

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.time_zero_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.time_zero_le

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.time_pred_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.time_pred_le

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.col_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.col_inj

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.col_succ_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.col_succ_ne

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.col_lt_wallP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.col_lt_wallP

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.eight_le_col' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.eight_le_col

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.eight_le_wallP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.eight_le_wallP

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.row_lt_wall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.row_lt_wall

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.hold_cp_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.hold_cp_box

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.hold_cp_wall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.hold_cp_wall

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.hold_cr_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.hold_cr_p

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.hold_cr_wall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.hold_cr_wall

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.hold_cr_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.hold_cr_one

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.held_pc_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.held_pc_one

/-- info: 'Minerva.Process.Deadlock.Token.Liveness.legalR_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Liveness.legalR_two
