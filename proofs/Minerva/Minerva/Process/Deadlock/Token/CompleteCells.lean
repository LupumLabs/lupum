import Minerva.Process.Deadlock.Token.RunSegment
import Minerva.Process.Deadlock.Token.Defs

/-!
# A clock, a token and one thread per counter: the cells of the honest run

## The question

Which cells does the honest run of `Complete` meet, and why is none of them excluded?

## What the module owns

* `period_eq`, `stride_eq`, `time_zero`, `time_one`, ...: the constants as linear terms in `n` and
  the products `q * period n`, `q * stride n`, which `omega` takes as atoms; `mul_step`.
* `nb_CP`, `nb_PC`, `nb_CR`, `nb_RC`, `nb_PR`, `nb_RP`, `nb_RR`: a cell is not excluded, read
  plane by plane from `Core`.
* `box_unpack`: a box cell names its check, its rule, its guard and its value.
* `cycle_box`, `raise_box`, `rule_box`, `end_box`: the box cells met by the cycle, on a free row,
  along the row of a rule, and at the end.

## Non-claims

Only the cells of the honest run; nothing about other vectors.
-/

namespace Minerva.Process.Deadlock.Token.Run

open Minerva.Process.Deadlock.Exclusion
open Minerva.Process.Deadlock.Clock (Check)

variable {k : ℕ} {n : ℕ} {cs : List (Check (k + 1))}

/-! ## Constants -/

theorem g_mul (v : ℕ) : g * v = 10 * v := rfl

theorem top_eq (n : ℕ) : top n = 10 * n := rfl

theorem period_eq (n : ℕ) : period n = 10 * n + 18 := rfl

theorem stride_eq (n : ℕ) : stride n = 20 * n + 20 := by
  unfold stride top g
  omega

theorem free_eq (n q : ℕ) : free n q = q * period n + 2 := by
  unfold free
  omega

theorem time_zero (n q : ℕ) : time n q 0 = q * period n + 6 := by
  unfold time free
  omega

theorem time_one (n q : ℕ) : time n q 1 = q * period n + 10 * n + 14 := by
  unfold time free top g
  omega

theorem col_eq (n q s : ℕ) : col n q s = time n q s + q * stride n + 2 := rfl

theorem tailStart_eq (n r : ℕ) : tailStart n r = r * period n + 6 := by
  unfold tailStart free
  omega

theorem meet_eq (n r : ℕ) : meet n r = r * period n + 8 := by
  unfold meet tailStart free
  omega

theorem wallP_eq (n r : ℕ) : wallP n r = r * period n + r * stride n + 8 := by
  unfold wallP meet tailStart free
  omega

theorem wall_eq (n r : ℕ) : wall n r = r * period n + 10 * n + 11 := by
  unfold wall meet tailStart free top g
  omega

theorem rounds_C (n r : ℕ) : rounds n r 0 = meet n r + 2 := rfl

theorem rounds_P (n r : ℕ) : rounds n r 1 = wallP n r + 2 := rfl

theorem rounds_R (n r : ℕ) {i : ℕ} (hi : 2 ≤ i) : rounds n r i = wall n r + 2 := by
  unfold rounds
  rw [if_neg (by omega), if_neg (by omega)]

theorem mul_step {a b : ℕ} (c : ℕ) (h : a < b) : a * c + c ≤ b * c := by
  have := Nat.mul_le_mul_right c (Nat.succ_le_of_lt h)
  rwa [Nat.succ_mul] at this

theorem pred_mul_add (j c : ℕ) (hj : 1 ≤ j) : (j - 1) * c + c = j * c := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.succ_mul]

/-! ## Cells plane by plane -/

private theorem not_bad_of_core {i j : Fin (k + 3)} {p q : ℕ}
    (h : ¬Core n cs i.val j.val p q) : ¬(table n cs).bad i j p q :=
  fun hb => h hb.2.2.2.2

theorem nb_CP {i j : Fin (k + 3)} (hi : i.val = 0) (hj : j.val = 1) {x y : ℕ}
    (h : LegalP n cs.length x y) : ¬(table n cs).bad i j x y := by
  apply not_bad_of_core
  rw [hi, hj]
  simpa [Core] using h

theorem nb_PC {i j : Fin (k + 3)} (hi : i.val = 1) (hj : j.val = 0) {x y : ℕ}
    (h : LegalP n cs.length y x) : ¬(table n cs).bad i j x y := by
  apply not_bad_of_core
  rw [hi, hj]
  simpa [Core] using h

theorem nb_CR {i j : Fin (k + 3)} (hi : i.val = 0) (hj : 2 ≤ j.val) {x y : ℕ}
    (h : LegalR n cs.length k (j.val - 2) x y) : ¬(table n cs).bad i j x y := by
  apply not_bad_of_core
  rw [hi]
  have h0 : j.val ≠ 0 := by omega
  have h1 : j.val ≠ 1 := by omega
  have h0' : (0 : ℕ) ≠ j.val := by omega
  simpa [Core, h0, h1, h0'] using h

theorem nb_RC {i j : Fin (k + 3)} (hi : 2 ≤ i.val) (hj : j.val = 0) {x y : ℕ}
    (h : LegalR n cs.length k (i.val - 2) y x) : ¬(table n cs).bad i j x y := by
  apply not_bad_of_core
  rw [hj]
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ 1 := by omega
  simpa [Core, h0, h1] using h

theorem nb_PR {i j : Fin (k + 3)} (hi : i.val = 1) (hj : 2 ≤ j.val) {x y : ℕ}
    (h : ¬BadP n cs (j.val - 2) x y) : ¬(table n cs).bad i j x y := by
  apply not_bad_of_core
  rw [hi]
  have h0 : j.val ≠ 0 := by omega
  have h1 : j.val ≠ 1 := by omega
  have h1' : (1 : ℕ) ≠ j.val := by omega
  simpa [Core, h0, h1, h1'] using h

theorem nb_RP {i j : Fin (k + 3)} (hi : 2 ≤ i.val) (hj : j.val = 1) {x y : ℕ}
    (h : ¬BadP n cs (i.val - 2) y x) : ¬(table n cs).bad i j x y := by
  apply not_bad_of_core
  rw [hj]
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ 1 := by omega
  simpa [Core, h0, h1] using h

/-- Two counter threads: only the wall of the lower one excludes. -/
theorem nb_RR {i j : Fin (k + 3)} (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) {x y : ℕ}
    (h1 : j.val = i.val + 1 → x ≠ wall n cs.length)
    (h2 : i.val = j.val + 1 → y ≠ wall n cs.length) : ¬(table n cs).bad i j x y := by
  apply not_bad_of_core
  have h0 : i.val ≠ 0 := by omega
  have h0' : j.val ≠ 0 := by omega
  have h1' : i.val ≠ 1 := by omega
  have h1'' : j.val ≠ 1 := by omega
  unfold Core
  simp only [h0, h0', h1', h1'', if_false]
  split_ifs with hij hlt
  · exact id
  · rintro ⟨hb, hx, -⟩
    exact h1 (by omega) hx
  · rintro ⟨hb, hx, -⟩
    exact h2 (by omega) hx

/-! ## Boxes -/

/-- A box cell names its check `q`, its rule `s`, its guard and its value `v`. -/
theorem box_unpack {a x y : ℕ} (hb : Box n cs a x y) :
    ∃ q, ∃ hq : q < cs.length, ∃ s v, s ≤ 1 ∧ v ≤ n ∧ x = col n q s ∧
      time n q s + g * v ≤ y + 2 ∧ y ≤ time n q s + g * v + 2 ∧
      ((s = 0 ∧ cs[q].c1.val = a ∧ cs[q].r1 = v) ∨ (s = 1 ∧ cs[q].c2.val = a ∧ cs[q].r2 = v)) := by
  obtain ⟨ci, hmem, h⟩ := hb
  obtain ⟨hq, hget⟩ : ∃ hq : ci.2 < cs.length, cs[ci.2] = ci.1 :=
    List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
  rcases h with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact ⟨ci.2, hq, 0, ci.1.r1, Nat.zero_le 1, h2, h3, h4, h5,
      Or.inl ⟨rfl, by rw [hget]; exact h1, by rw [hget]⟩⟩
  · exact ⟨ci.2, hq, 1, ci.1.r2, le_rfl, h2, h3, h4, h5,
      Or.inr ⟨rfl, by rw [hget]; exact h1, by rw [hget]⟩⟩

/-- In the cycle with token `j` at clock `t`, P one step into round `t + j U` or at its end, and
a counter thread at `t + g w + 2`, meet no box: on the column of a rule of check `j` the counter
thread stands above the box rows, and the columns of other checks lie outside the clock range of
token `j`. -/
theorem cycle_box {t j w δ a y : ℕ} (hlo : j = 0 ∨ time n (j - 1) 0 ≤ t)
    (hhi : j < cs.length → t + 1 ≤ time n j 1) (hδ : δ ≤ 1) (hy : y = t + g * w + 2) :
    ¬Box n cs a (t + j * stride n + δ) y := by
  intro hb
  obtain ⟨q, hq, s, v, hs, hv, hx, h1, h2, -⟩ := box_unpack hb
  rw [col_eq] at hx
  rw [g_mul] at hy h1 h2
  have hP := period_eq n
  have hU := stride_eq n
  have hs' : q * period n + 6 ≤ time n q s ∧ time n q s ≤ q * period n + 10 * n + 14 := by
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    · rw [time_zero]; omega
    · rw [time_one]; omega
  rcases Nat.lt_trichotomy q j with hlt | rfl | hgt
  · have := mul_step (period n) hlt
    have := mul_step (stride n) hlt
    rcases hlo with h0 | hlo
    · omega
    have := time_zero n (j - 1)
    have := pred_mul_add j (period n) (by omega)
    omega
  · omega
  · have := mul_step (period n) hgt
    have := mul_step (stride n) hgt
    have := hhi (by omega)
    have := time_one n j
    omega

/-- On the free row of check `q`, P's column is no box column. -/
theorem raise_box {q a y : ℕ} : ¬Box n cs a (free n q + q * stride n) y := by
  intro hb
  obtain ⟨q', hq', s, v, hs, hv, hx, -, -, -⟩ := box_unpack hb
  rw [col_eq, free_eq] at hx
  have hP := period_eq n
  have hU := stride_eq n
  have hs' : q' * period n + 6 ≤ time n q' s ∧ time n q' s ≤ q' * period n + 10 * n + 14 := by
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    · rw [time_zero]; omega
    · rw [time_one]; omega
  rcases Nat.lt_trichotomy q' q with hlt | rfl | hgt
  · have := mul_step (period n) hlt
    have := mul_step (stride n) hlt
    omega
  · omega
  · have := mul_step (period n) hgt
    have := mul_step (stride n) hgt
    omega

/-- Along the row of rule `s` of check `q` the counter threads stand at `time + g w + 1`; the only
box they can meet is the rule's own, and only with the guard at the forbidden value. -/
theorem rule_box {q s h w a : ℕ} (hq : q < cs.length) (hs : s ≤ 1) (hw : w ≤ n)
    (h1 : time n q s + q * stride n ≤ h) (h2 : h < time n q s + q * stride n + stride n)
    (hb : Box n cs a (h + 1) (time n q s + g * w + 1)) :
    (s = 0 ∧ cs[q].c1.val = a ∧ cs[q].r1 = w) ∨ (s = 1 ∧ cs[q].c2.val = a ∧ cs[q].r2 = w) := by
  obtain ⟨q', hq', s', v, hs', hv, hx, h3, h4, hguard⟩ := box_unpack hb
  rw [col_eq] at hx
  simp only [g_mul] at h3 h4
  have hP := period_eq n
  have hU := stride_eq n
  have hT : ∀ q s, s ≤ 1 → q * period n + 6 ≤ time n q s ∧
      time n q s ≤ q * period n + 10 * n + 14 := by
    intro q s hs
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    · rw [time_zero]; omega
    · rw [time_one]; omega
  have := hT q s hs
  have := hT q' s' hs'
  rcases Nat.lt_trichotomy q' q with hlt | rfl | hgt
  · have := mul_step (period n) hlt
    have := mul_step (stride n) hlt
    omega
  · have t0 := time_zero n q'
    have t1 := time_one n q'
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    · obtain rfl | rfl : s' = 0 ∨ s' = 1 := by omega
      · have hvw : v = w := by omega
        subst hvw
        exact hguard
      · omega
    · obtain rfl | rfl : s' = 0 ∨ s' = 1 := by omega
      · omega
      · have hvw : v = w := by omega
        subst hvw
        exact hguard
  · have := mul_step (period n) hgt
    have := mul_step (stride n) hgt
    omega

/-- At the end P stands one below its wall, right of every box column. -/
theorem end_box {a y : ℕ} : ¬Box n cs a (wallP n cs.length - 1) y := by
  intro hb
  obtain ⟨q, hq, s, v, hs, hv, hx, -, -, -⟩ := box_unpack hb
  rw [col_eq, wallP_eq] at hx
  have hP := period_eq n
  have hU := stride_eq n
  have hs' : q * period n + 6 ≤ time n q s ∧ time n q s ≤ q * period n + 10 * n + 14 := by
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    · rw [time_zero]; omega
    · rw [time_one]; omega
  have := mul_step (period n) hq
  have := mul_step (stride n) hq
  omega

end Minerva.Process.Deadlock.Token.Run

/-- info: 'Minerva.Process.Deadlock.Token.Run.g_mul' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.g_mul

/-- info: 'Minerva.Process.Deadlock.Token.Run.top_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.top_eq

/-- info: 'Minerva.Process.Deadlock.Token.Run.period_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.period_eq

/-- info: 'Minerva.Process.Deadlock.Token.Run.stride_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.stride_eq

/-- info: 'Minerva.Process.Deadlock.Token.Run.free_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.free_eq

/-- info: 'Minerva.Process.Deadlock.Token.Run.time_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.time_zero

/-- info: 'Minerva.Process.Deadlock.Token.Run.time_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.time_one

/-- info: 'Minerva.Process.Deadlock.Token.Run.col_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.col_eq

/-- info: 'Minerva.Process.Deadlock.Token.Run.tailStart_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.tailStart_eq

/-- info: 'Minerva.Process.Deadlock.Token.Run.meet_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.meet_eq

/-- info: 'Minerva.Process.Deadlock.Token.Run.wallP_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.wallP_eq

/-- info: 'Minerva.Process.Deadlock.Token.Run.wall_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.wall_eq

/-- info: 'Minerva.Process.Deadlock.Token.Run.rounds_C' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.rounds_C

/-- info: 'Minerva.Process.Deadlock.Token.Run.rounds_P' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.rounds_P

/-- info: 'Minerva.Process.Deadlock.Token.Run.rounds_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.rounds_R

/-- info: 'Minerva.Process.Deadlock.Token.Run.mul_step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.mul_step

/-- info: 'Minerva.Process.Deadlock.Token.Run.pred_mul_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.pred_mul_add

/-- info: 'Minerva.Process.Deadlock.Token.Run.nb_CP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.nb_CP

/-- info: 'Minerva.Process.Deadlock.Token.Run.nb_PC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.nb_PC

/-- info: 'Minerva.Process.Deadlock.Token.Run.nb_CR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.nb_CR

/-- info: 'Minerva.Process.Deadlock.Token.Run.nb_RC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.nb_RC

/-- info: 'Minerva.Process.Deadlock.Token.Run.nb_PR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.nb_PR

/-- info: 'Minerva.Process.Deadlock.Token.Run.nb_RP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.nb_RP

/-- info: 'Minerva.Process.Deadlock.Token.Run.nb_RR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.nb_RR

/-- info: 'Minerva.Process.Deadlock.Token.Run.box_unpack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.box_unpack

/-- info: 'Minerva.Process.Deadlock.Token.Run.cycle_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.cycle_box

/-- info: 'Minerva.Process.Deadlock.Token.Run.raise_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.raise_box

/-- info: 'Minerva.Process.Deadlock.Token.Run.rule_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.rule_box

/-- info: 'Minerva.Process.Deadlock.Token.Run.end_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.end_box
