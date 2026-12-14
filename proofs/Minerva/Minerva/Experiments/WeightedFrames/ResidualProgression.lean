import Minerva.Experiments.WeightedFrames.CreditIndex
import Mathlib.Algebra.GCDMonoid.Finset

/-! The quantitative part of the three-atom witness. The input is the index on
the empty row, starting at its first false potential. A minimum-demand step
preserves its parity. In each least-common-multiple block, a mixing demand
crosses from the odd seed band to the even band and back. The ladder order
forces a gain of at least three at each crossing. -/

namespace Minerva.Experiments.WeightedFrames.ResidualProgression

open Minerva.Intuit.WeightedObserver
open Minerva.Intuit.WeightedObserver.NeutralSpending (BudgetAccess)

/-- Offset from the first false potential to the chosen odd seed. -/
def seedOffset (g d δ : ℕ) : ℕ := δ - Nat.gcd g d

private theorem add_mul_mod_of_dvd (a n : ℕ) {g p : ℕ} (period : g ∣ p) :
    (a + n * p) % g = a % g := by
  obtain ⟨k, rfl⟩ := period
  rw [show n * (g * k) = (n * k) * g by ac_rfl, Nat.add_mul_mod_self_right]

private theorem lcm_eq_orbitLength_mul (g d : ℕ) :
    Nat.lcm g d = (g / Nat.gcd g d) * d := by
  rw [Nat.lcm_eq_mul_div, Nat.mul_comm g d, Nat.mul_div_assoc _ (Nat.gcd_dvd_left g d),
    Nat.mul_comm]

/-- A positive hop count strictly within the cycle realizes its positive gcd shift. -/
private theorem exists_gcd_hop {g d : ℕ} (gcdPos : 0 < Nat.gcd g d)
    (gcdLt : Nat.gcd g d < g) :
    ∃ j, 0 < j ∧ j < g / Nat.gcd g d ∧ (j * d) % g = Nat.gcd g d := by
  let L := g / Nat.gcd g d
  have lengthPos : 0 < L := Nat.div_pos gcdLt.le gcdPos
  obtain ⟨k, _, hk⟩ := Nat.exists_mul_mod_eq_gcd (k := g) (n := d)
    (by simpa [Nat.gcd_comm] using gcdLt)
  have period : g ∣ L * d := by
    rw [← lcm_eq_orbitLength_mul]
    exact Nat.dvd_lcm_left g d
  have split : k * d = (k % L) * d + (k / L) * (L * d) := by
    calc
      k * d = (k % L + (k / L) * L) * d := by rw [Nat.mod_add_div']
      _ = _ := by ring
  have hit : ((k % L) * d) % g = Nat.gcd g d := by
    rw [← add_mul_mod_of_dvd ((k % L) * d) (k / L) period, ← split, Nat.mul_comm _ d]
    simpa [Nat.gcd_comm] using hk
  refine ⟨k % L, ?_, Nat.mod_lt _ lengthPos, hit⟩
  by_contra! zero
  rw [Nat.eq_zero_of_le_zero zero] at hit
  simp at hit
  omega

private theorem parity_eq_remainder {H : ℕ → ℕ} {g : ℕ}
    (step : ∀ r, H (r + g) % 2 = H r % 2) (r : ℕ) : H r % 2 = H (r % g) % 2 := by
  have repeated (a n : ℕ) : H (a + n * g) % 2 = H a % 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul, ← Nat.add_assoc, step, ih]
  simpa only [Nat.mod_add_div'] using repeated (r % g) (r / g)

private theorem exists_adjacent_change {f : ℕ → ℕ} {a b : ℕ}
    (ab : a ≤ b) (different : f a ≠ f b) :
    ∃ j, a ≤ j ∧ j < b ∧ f j ≠ f (j + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ab
  induction k with
  | zero => simp at different
  | succ k ih =>
    by_cases last : f (a + k) = f (a + k + 1)
    · have earlier : f a ≠ f (a + k) := fun same => different (same.trans last)
      obtain ⟨j, aj, jb, change⟩ := ih (by omega) earlier
      exact ⟨j, aj, by omega, change⟩
    · exact ⟨a + k, by omega, by omega, last⟩

private theorem gain_of_parity_change {a b : ℕ} (access : BudgetAccess b a)
    (different : a % 2 ≠ b % 2) : a + 3 ≤ b := by
  unfold BudgetAccess at access
  omega

private theorem cycle_gain {g d δ : ℕ} (H : ℕ → ℕ) (gapPos : 0 < δ) (gapLt : δ < g)
    (dPos : 0 < d) (mixes : ¬ g ∣ d)
    (seed : ∀ r < g, H r = if r < δ then 3 else 4)
    (step : ∀ r, H (r + g) % 2 = H r % 2)
    (access : ∀ r, BudgetAccess (H (r + d)) (H r)) (n : ℕ) :
    H (seedOffset g d δ + n * Nat.lcm g d) + 6 ≤
      H (seedOffset g d δ + (n + 1) * Nat.lcm g d) := by
  let h := Nat.gcd g d
  let L := g / h
  let P := Nat.lcm g d
  let u := seedOffset g d δ
  have gPos : 0 < g := by omega
  have hPos : 0 < h := Nat.gcd_pos_of_pos_right _ dPos
  have hLe : h ≤ g := Nat.le_of_dvd gPos (Nat.gcd_dvd_left g d)
  have hLt : h < g := by
    by_contra! ge
    have same : h = g := by omega
    exact mixes (same ▸ Nat.gcd_dvd_right g d)
  have hP : P = L * d := lcm_eq_orbitLength_mul g d
  have uEq : u = δ - h := rfl
  have uLt : u < δ := by omega
  have crossing : δ ≤ u + h := by omega
  have crossingLt : u + h < g := by omega
  obtain ⟨m, mPos, mLt, hit⟩ := exists_gcd_hop hPos hLt
  let path (j : ℕ) := H (u + n * P + j * d)
  have hop (j : ℕ) : BudgetAccess (path (j + 1)) (path j) := by
    simpa only [path, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] using
      access (u + n * P + j * d)
  have nondecreasing : Monotone path := monotone_nat_of_le_succ fun j => by
    have next := hop j
    unfold BudgetAccess at next
    omega
  have odd (k : ℕ) : H (u + k * P) % 2 = 1 := by
    rw [parity_eq_remainder step, add_mul_mod_of_dvd u k (Nat.dvd_lcm_left g d),
      Nat.mod_eq_of_lt (by omega : u < g), seed u (by omega), if_pos uLt]
  have first : path 0 % 2 = 1 := by simpa only [path, Nat.zero_mul, Nat.add_zero] using odd n
  have lastEval : u + n * P + L * d = u + (n + 1) * P := by
    rw [← hP, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have last : path L % 2 = 1 := by simpa only [path, lastEval] using odd (n + 1)
  have middleMod : (u + n * P + m * d) % g = u + h := by
    rw [show u + n * P + m * d = u + m * d + n * P by ac_rfl,
      add_mul_mod_of_dvd (u + m * d) n (Nat.dvd_lcm_left g d), Nat.add_mod, hit,
      Nat.mod_eq_of_lt (by omega : u < g), Nat.mod_eq_of_lt crossingLt]
  have middle : path m % 2 = 0 := by
    change H (u + n * P + m * d) % 2 = 0
    rw [parity_eq_remainder step, middleMod, seed _ crossingLt, if_neg (by omega)]
  have firstChange : path 0 % 2 ≠ path m % 2 := by rw [first, middle]; decide
  have secondChange : path m % 2 ≠ path L % 2 := by rw [middle, last]; decide
  obtain ⟨j, _, jm, jChange⟩ :=
    exists_adjacent_change (f := fun i => path i % 2) mPos.le firstChange
  obtain ⟨k, mk, kL, kChange⟩ :=
    exists_adjacent_change (f := fun i => path i % 2) mLt.le secondChange
  have jGain := gain_of_parity_change (hop j) jChange
  have kGain := gain_of_parity_change (hop k) kChange
  have startLe := nondecreasing (Nat.zero_le j)
  have between := nondecreasing (show j + 1 ≤ k by omega)
  have endLe : path (k + 1) ≤ path L := nondecreasing (Nat.succ_le_of_lt (show k < L from kL))
  have bound : path 0 + 6 ≤ path L := by omega
  simpa only [path, Nat.zero_mul, Nat.add_zero, lastEval] using bound

/-- The original two seed values, parity preservation under the minimum demand,
and ladder accessibility under one mixing demand suffice for the quantitative
bound. `H r` is the index at potential `M + r`. -/
theorem lower_bound {g d δ : ℕ} (H : ℕ → ℕ) (gapPos : 0 < δ) (gapLt : δ < g)
    (dPos : 0 < d) (mixes : ¬ g ∣ d)
    (seed : ∀ r < g, H r = if r < δ then 3 else 4)
    (step : ∀ r, H (r + g) % 2 = H r % 2)
    (access : ∀ r, BudgetAccess (H (r + d)) (H r)) (n : ℕ) :
    3 + 6 * n ≤ H (seedOffset g d δ + n * Nat.lcm g d) := by
  induction n with
  | zero =>
    have gcdPos : 0 < Nat.gcd g d := Nat.gcd_pos_of_pos_right _ dPos
    have oddSeed : seedOffset g d δ < δ := by unfold seedOffset; omega
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul, seed _ (oddSeed.trans gapLt),
      if_pos oddSeed, le_refl]
  | succ n ih =>
    have gain := cycle_gain H gapPos gapLt dPos mixes seed step access n
    rw [Nat.mul_succ]
    omega

/-- On the original potential scale the progression lies in one residue of the
gcd of the entire menu. The gcd of the selected pair chooses the seed instead. -/
theorem menu_progression (menu : Menu) (nonempty : menu.demands.Nonempty) {M δ d : ℕ}
    (H : ℕ → ℕ) (gapPos : 0 < δ) (gapLt : δ < menu.minimum nonempty)
    (member : d ∈ menu.demands) (mixes : ¬ menu.minimum nonempty ∣ d)
    (seed : ∀ r < menu.minimum nonempty, H (M + r) = if r < δ then 3 else 4)
    (step : ∀ q, M ≤ q → H (q + menu.minimum nonempty) % 2 = H q % 2)
    (access : ∀ q s, M ≤ q → Spendable menu s → BudgetAccess (H (q + s)) (H q))
    (n : ℕ) :
    let g := menu.minimum nonempty
    let e := menu.demands.gcd id
    let u := M + seedOffset g d δ
    let q := u + n * Nat.lcm g d
    q % e = u % e ∧ 3 + 6 * n ≤ H q := by
  dsimp only
  let g := menu.minimum nonempty
  have divisor : menu.demands.gcd id ∣ d := Finset.gcd_dvd (f := id) member
  have spend : Spendable menu d := by simpa using spendable_mul menu member 1
  refine ⟨add_mul_mod_of_dvd _ _ (divisor.trans (Nat.dvd_lcm_right g d)), ?_⟩
  simpa only [← Nat.add_assoc] using
    lower_bound (fun r => H (M + r)) gapPos gapLt (menu.positive d member) mixes seed
      (fun r => by simpa only [Nat.add_assoc] using step (M + r) (by omega))
      (fun r => by simpa only [Nat.add_assoc] using access (M + r) d (by omega) spend) n

/-! ## Controls on the arithmetic hypotheses -/

/-- The consecutive potentials straddling the seed boundary are one unit
apart. Their indices differ by one, and that unit is unavailable to spend. -/
theorem consecutive_seeds_have_no_spend (menu : Menu) (nonempty : menu.demands.Nonempty)
    {δ : ℕ} (H : ℕ → ℕ) (gapPos : 0 < δ) (gapLt : δ < menu.minimum nonempty)
    (seed : ∀ r < menu.minimum nonempty, H r = if r < δ then 3 else 4) :
    ¬ Spendable menu 1 ∧ ¬ BudgetAccess (H δ) (H (δ - 1)) := by
  constructor
  · intro spend
    have least := minimum_le_of_spendable menu nonempty spend Nat.one_pos
    omega
  · rw [seed δ gapLt, if_neg (Nat.lt_irrefl δ), seed (δ - 1) (by omega), if_pos (by omega)]
    unfold BudgetAccess
    decide

/-- With minimum 2 and only even expenditures, both parities can survive
forever at bounded values, even when every permitted hop obeys the ladder order. -/
theorem principal_allows_bounded_row :
    ∃ H : ℕ → ℕ,
      (∀ r < 2, H r = if r < 1 then 3 else 4) ∧
      (∀ r, H (r + 2) % 2 = H r % 2) ∧
      (∀ r s, 2 ∣ s → BudgetAccess (H (r + s)) (H r)) ∧
      (∀ r, H r ≤ 4) := by
  refine ⟨fun r => 3 + r % 2, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · intro r small
    split <;> omega
  · intro r
    omega
  · intro r s permitted
    exact Or.inl (congrArg (3 + ·) (by simpa using add_mul_mod_of_dvd r 1 permitted))
  · intro r
    omega

/-- With minimum 2 and mixing demand 3, monotone demand moves can gain just
one at each parity change. Even the two-valued minimum jump survives here. -/
theorem monotonicity_alone_allows_unit_hops :
    ∃ H : ℕ → ℕ,
      (∀ r < 2, H r = if r < 1 then 3 else 4) ∧
      (∀ r, H (r + 2) = H r ∨ H (r + 2) = H r + 2) ∧
      (∀ r, H (r + 3) = H r + 1) ∧ H 6 < 3 + 6 := by
  refine ⟨fun r => 3 + r / 3 + (r % 3) % 2, ?_, ?_, ?_, by decide⟩ <;> dsimp only
  · intro r small
    split <;> omega
  · intro r
    omega
  · intro r
    omega

/-- The normalized arithmetic of the `{4, 6}` example permits the odd residue
to remain bounded while the progression in the even residue is unbounded. -/
theorem nonselected_residue_can_be_bounded :
    ∃ H : ℕ → ℕ,
      (∀ r < 4, H r = if r < 1 then 3 else 4) ∧
      (∀ r, H (r + 4) % 2 = H r % 2) ∧
      (∀ r, BudgetAccess (H (r + 6)) (H r)) ∧
      (∀ r, r % 2 = 1 → H r = 4) ∧ (∀ n, H (n * 12) = 3 + 6 * n) := by
  refine ⟨fun r => if r % 2 = 0 then 3 + r / 2 else 4, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · intro r small
    split <;> split <;> omega
  · intro r
    split <;> split <;> omega
  · intro r
    unfold BudgetAccess
    split <;> split <;> omega
  · intro r odd
    simp [odd]
  · intro n
    split <;> omega

/-- The lower bound is one-sided. A five-unit mixing demand is compatible
with an increase of five at each of the cycle's two changes. -/
theorem cycle_gain_can_exceed_six :
    ∃ H : ℕ → ℕ,
      (∀ r < 2, H r = if r < 1 then 3 else 4) ∧
      (∀ r, H (r + 2) % 2 = H r % 2) ∧
      (∀ r, BudgetAccess (H (r + 5)) (H r)) ∧
      3 + 6 < H (seedOffset 2 5 1 + Nat.lcm 2 5) := by
  refine ⟨fun r => 3 + r, ?_, ?_, ?_, by decide⟩ <;> dsimp only
  · intro r small
    split <;> omega
  · intro r
    omega
  · intro r
    exact Or.inr (by omega)

end Minerva.Experiments.WeightedFrames.ResidualProgression

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualProgression.lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualProgression.lower_bound

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualProgression.menu_progression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualProgression.menu_progression

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualProgression.consecutive_seeds_have_no_spend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualProgression.consecutive_seeds_have_no_spend

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualProgression.principal_allows_bounded_row' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualProgression.principal_allows_bounded_row

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualProgression.monotonicity_alone_allows_unit_hops' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualProgression.monotonicity_alone_allows_unit_hops

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualProgression.nonselected_residue_can_be_bounded' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualProgression.nonselected_residue_can_be_bounded

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualProgression.cycle_gain_can_exceed_six' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualProgression.cycle_gain_can_exceed_six
