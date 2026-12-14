import Minerva.Process.Deadlock.Clock.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# A clock and one thread per counter: arithmetic

Leads, rows and windows as linear facts, and the one nonlinear fact: two leads of distinct threads
determine both values.

## What the module owns

* `lead_zero`, `lead_mono`, `lead_gap`, `lead_le_span`: leads grow by at least `g` per value and
  stay within the span.
* `period_eq`, `win_eq`, `horizon_eq`, `row_succ`, `row_lt`, `row_le`, `rounds_zero`,
  `rounds_pos`: rows are a period apart; the definitions unfolded.
* `scale_inj`: for distinct threads `t, u` in `1..k` and values up to `n`, the difference
  `(k n + t) p - (k n + u) q` determines `p` and `q`.
* `lead_sep`: so the differences of leads of two distinct pairs of values are `g` apart.
* `div_band`: the value of a lead plus a remainder below `g`.

## Non-claims

`scale_inj` needs both values at most `n`; a check naming a larger value is ignored by the table.

## Citations

`scale_inj` is Lemma 1 of the linear proof in the RQ619a research packet (kept outside the
repository), with a direct proof.
-/

namespace Minerva.Process.Deadlock.Clock

theorem lead_zero (k n t : ℕ) : lead k n t 0 = 0 := by simp [lead]

theorem lead_mono (k n t : ℕ) {w w' : ℕ} (h : w ≤ w') : lead k n t w ≤ lead k n t w' :=
  Nat.mul_le_mul_left _ h

theorem lead_gap {k n t w w' : ℕ} (ht : 1 ≤ t) (h : w < w') :
    lead k n t w + 10 ≤ lead k n t w' := by
  unfold lead g
  have h1 : (k * n + t) * 10 * (w + 1) ≤ (k * n + t) * 10 * w' := Nat.mul_le_mul_left _ h
  rw [Nat.mul_succ] at h1
  omega

theorem lead_le_span {k n t w : ℕ} (ht : t ≤ k) (hw : w ≤ n) : lead k n t w ≤ span k n := by
  unfold span lead
  exact Nat.mul_le_mul (Nat.mul_le_mul_right g (by omega)) hw

theorem period_eq (k n : ℕ) : period k n = 2 * span k n + 20 := rfl

theorem win_eq (k n i : ℕ) : win k n i = row k n i + span k n + 8 := rfl

theorem horizon_eq (k n r : ℕ) : horizon k n r = row k n r + span k n + 8 := rfl

theorem row_zero (k n : ℕ) : row k n 0 = 2 := by simp [row]

theorem row_succ (k n i : ℕ) : row k n (i + 1) = row k n i + period k n := by
  unfold row
  rw [Nat.succ_mul]
  omega

theorem row_lt {k n i j : ℕ} (h : i < j) : row k n i + period k n ≤ row k n j := by
  unfold row
  have := Nat.mul_le_mul_right (period k n) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this
  omega

theorem row_le {k n i j : ℕ} (h : i ≤ j) : row k n i ≤ row k n j := by
  unfold row
  have := Nat.mul_le_mul_right (period k n) h
  omega

theorem rounds_zero (k n r : ℕ) : rounds k n r 0 = horizon k n r + 8 := by simp [rounds]

theorem rounds_pos {k n r t : ℕ} (ht : t ≠ 0) :
    rounds k n r t = horizon k n r + 8 + lead k n t n + 8 := by simp [rounds, ht]

/-- Two scales of distinct threads determine both values. -/
theorem scale_inj {k n t u p q p' q' : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hu : 1 ≤ u) (huk : u ≤ k)
    (htu : t ≠ u) (hp : p ≤ n) (hp' : p' ≤ n)
    (h : (k * n + t) * p + (k * n + u) * q' = (k * n + t) * p' + (k * n + u) * q) :
    p = p' ∧ q = q' := by
  have hz : ((k : ℤ) * n + t) * p + (k * n + u) * q' = (k * n + t) * p' + (k * n + u) * q := by
    exact_mod_cast h
  have h2 : ((t : ℤ) - u) * (p - p') = (k * n + u) * ((q - q') - (p - p')) := by
    linear_combination hz
  have hdvd : ((k : ℤ) * n + u) ∣ ((t : ℤ) - u) * (p - p') := ⟨_, h2⟩
  have habs : |((t : ℤ) - u) * (p - p')| < (k : ℤ) * n + u := by
    rw [abs_mul]
    have h3 : |(t : ℤ) - u| ≤ (k : ℤ) - 1 := by
      rw [abs_le]; constructor <;> omega
    have h4 : |(p : ℤ) - p'| ≤ (n : ℤ) := by
      rw [abs_le]; constructor <;> omega
    have h5 : |(t : ℤ) - u| * |(p : ℤ) - p'| ≤ ((k : ℤ) - 1) * n :=
      mul_le_mul h3 h4 (abs_nonneg _) (by omega)
    have h6 : ((k : ℤ) - 1) * n = k * n - n := by ring
    omega
  have h0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
  have hpp : (p : ℤ) - p' = 0 := by
    rcases mul_eq_zero.mp h0 with h7 | h7
    · omega
    · exact h7
  rw [h0] at h2
  have hqq : ((q : ℤ) - q') - (p - p') = 0 := by
    rcases mul_eq_zero.mp h2.symm with h7 | h7
    · have : (0 : ℤ) ≤ (k : ℤ) * n := by positivity
      omega
    · exact h7
  constructor <;> omega

/-- Differences of leads of two distinct pairs of values are `g` apart. -/
theorem lead_sep {k n t u p q p' q' : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hu : 1 ≤ u) (huk : u ≤ k)
    (htu : t ≠ u) (hp : p ≤ n) (hp' : p' ≤ n) (hne : ¬(p = p' ∧ q = q')) :
    lead k n t p + lead k n u q' + 10 ≤ lead k n t p' + lead k n u q ∨
      lead k n t p' + lead k n u q + 10 ≤ lead k n t p + lead k n u q' := by
  have hA : (k * n + t) * p + (k * n + u) * q' ≠ (k * n + t) * p' + (k * n + u) * q :=
    fun h => hne (scale_inj ht htk hu huk htu hp hp' h)
  have e : ∀ s w : ℕ, lead k n s w = 10 * ((k * n + s) * w) := by
    intro s w
    unfold lead g
    ring
  rw [e, e, e, e]
  omega

/-- The value of a lead plus a remainder below the spacing. -/
theorem div_band {k n t : ℕ} (ht : 1 ≤ t) (w : ℕ) {r : ℕ} (hr : r < 10) :
    (lead k n t w + r) / ((k * n + t) * g) = w := by
  have hs : 10 ≤ (k * n + t) * g := by unfold g; omega
  unfold lead
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega),
    Nat.zero_add]

end Minerva.Process.Deadlock.Clock

/-- info: 'Minerva.Process.Deadlock.Clock.lead_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.lead_zero

/-- info: 'Minerva.Process.Deadlock.Clock.lead_mono' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.lead_mono

/-- info: 'Minerva.Process.Deadlock.Clock.lead_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.lead_gap

/-- info: 'Minerva.Process.Deadlock.Clock.lead_le_span' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.lead_le_span

/-- info: 'Minerva.Process.Deadlock.Clock.period_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.period_eq

/-- info: 'Minerva.Process.Deadlock.Clock.win_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.win_eq

/-- info: 'Minerva.Process.Deadlock.Clock.horizon_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.horizon_eq

/-- info: 'Minerva.Process.Deadlock.Clock.row_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.row_zero

/-- info: 'Minerva.Process.Deadlock.Clock.row_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.row_succ

/-- info: 'Minerva.Process.Deadlock.Clock.row_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.row_lt

/-- info: 'Minerva.Process.Deadlock.Clock.row_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.row_le

/-- info: 'Minerva.Process.Deadlock.Clock.rounds_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.rounds_zero

/-- info: 'Minerva.Process.Deadlock.Clock.rounds_pos' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.rounds_pos

/-- info: 'Minerva.Process.Deadlock.Clock.scale_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.scale_inj

/-- info: 'Minerva.Process.Deadlock.Clock.lead_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.lead_sep

/-- info: 'Minerva.Process.Deadlock.Clock.div_band' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.div_band
