import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option warningAsError true

/-! Private marginal equations and the two-path doubling recurrence. -/

namespace Minerva.Experiments.AdditiveCapTradeRecurrence

open scoped BigOperators

/-- Signed coordinates in the local order p1, p2, p3, p5 and q2, q3, q4, q5, q6. -/
structure Fragment where
  positiveSites : Fin 4 → Int
  negativeSites : Fin 5 → Int

/-- The residual coefficients at the shared input and output remain outside these rows. -/
structure PrivateBalance (f : Fragment) : Prop where
  xOne : f.positiveSites 1 + f.negativeSites 0 = 0
  xTwo : f.positiveSites 2 + f.negativeSites 1 = 0
  xFour : f.positiveSites 3 + f.negativeSites 4 = 0
  yFour : f.positiveSites 0 + f.negativeSites 1 = 0
  yTwo : f.positiveSites 1 + f.negativeSites 4 = 0
  zThree : f.positiveSites 0 + f.negativeSites 0 = 0
  zTwo : f.positiveSites 2 + f.negativeSites 2 = 0
  zOne : f.positiveSites 3 + f.negativeSites 3 = 0

/-- The private equations determine all nine signed counts from one coordinate. -/
theorem PrivateBalance.one_parameter {f : Fragment} (balanced : PrivateBalance f) :
    (∀ p, f.positiveSites p = f.positiveSites 0) ∧
      ∀ q, f.negativeSites q = -f.positiveSites 0 := by
  obtain ⟨xOne, xTwo, xFour, yFour, yTwo, zThree, zTwo, zOne⟩ := balanced
  constructor
  · intro p
    fin_cases p
    · rfl
    · change f.positiveSites 1 = f.positiveSites 0
      omega
    · change f.positiveSites 2 = f.positiveSites 0
      omega
    · change f.positiveSites 3 = f.positiveSites 0
      omega
  · intro q
    fin_cases q
    · change f.negativeSites 0 = -f.positiveSites 0
      omega
    · change f.negativeSites 1 = -f.positiveSites 0
      omega
    · change f.negativeSites 2 = -f.positiveSites 0
      omega
    · change f.negativeSites 3 = -f.positiveSites 0
      omega
    · change f.negativeSites 4 = -f.positiveSites 0
      omega

/-- Local level names before the axes are sorted by the separator. -/
abbrev LocalCell := Fin 5 × Fin 5 × Fin 5

private def positiveCells : Fin 4 → LocalCell :=
  ![(0, 4, 3), (1, 2, 4), (2, 1, 2), (4, 0, 1)]

private def negativeCells : Fin 5 → LocalCell :=
  ![(1, 3, 3), (2, 4, 0), (3, 0, 2), (3, 1, 1), (4, 2, 0)]

/-- A signed coordinate bucket of the nine local sites. -/
def Fragment.marginal (f : Fragment) (axis : LocalCell → Fin 5) (level : Fin 5) : Int :=
  (∑ p, if axis (positiveCells p) = level then f.positiveSites p else 0) +
  (∑ q, if axis (negativeCells q) = level then f.negativeSites q else 0)

/-- Eight zero rows of the actual local incidence pattern determine the fragment. -/
theorem PrivateBalance.of_marginals {f : Fragment}
    (xOne : f.marginal (·.1) 1 = 0) (xTwo : f.marginal (·.1) 2 = 0)
    (xFour : f.marginal (·.1) 4 = 0) (yFour : f.marginal (·.2.1) 4 = 0)
    (yTwo : f.marginal (·.2.1) 2 = 0) (zThree : f.marginal (·.2.2) 3 = 0)
    (zTwo : f.marginal (·.2.2) 2 = 0) (zOne : f.marginal (·.2.2) 1 = 0) :
    PrivateBalance f := by
  simp (config := { decide := true })
    [Fragment.marginal, positiveCells, negativeCells, Fin.sum_univ_succ]
    at xOne xTwo xFour yFour yTwo zThree zTwo zOne
  exact ⟨xOne, xTwo, xFour, yFour, yTwo, zThree, zTwo, zOne⟩

/-- For a unit anchor, the first axis has `1` at level `0` and `-2` at level `3`,
the second has `-1` at level `3`, and the third has `1` at level `4` and
`-2` at level `0`. All other levels balance. -/
theorem PrivateBalance.marginal_residual {f : Fragment} (balanced : PrivateBalance f) :
    let anchor := f.positiveSites 0
    (∀ level, f.marginal (·.1) level = if level = 0 then anchor
      else if level = 3 then -2 * anchor else 0) ∧
    (∀ level, f.marginal (·.2.1) level = if level = 3 then -anchor else 0) ∧
    (∀ level, f.marginal (·.2.2) level = if level = 4 then anchor
      else if level = 0 then -2 * anchor else 0) := by
  obtain ⟨positive, negative⟩ := balanced.one_parameter
  have anchor (p : Fin 4) : f.positiveSites p = f.positiveSites 0 := positive p
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> intro level <;> fin_cases level <;>
    simp (config := { decide := true }) [Fragment.marginal, positiveCells, negativeCells, Fin.sum_univ_succ, anchor, negative] <;>
    omega

/-- Two nonempty paths of equally many fragments, with opposite signs on the second path. -/
structure Paths (n : Nat) where
  first : Fin (n + 1) → Fragment
  second : Fin (n + 1) → Fragment

/-- Private balance together with the first-axis equations at the shared start
and adjacent links. -/
structure Paths.Balanced {n : Nat} (paths : Paths n) : Prop where
  privateFirst : ∀ i, PrivateBalance (paths.first i)
  privateSecond : ∀ i, PrivateBalance (paths.second i)
  start : (paths.first 0).positiveSites 0 + (paths.second 0).positiveSites 0 = 0
  nextFirst : ∀ i : Fin n,
    (paths.first i.succ).positiveSites 0 = 2 * (paths.first i.castSucc).positiveSites 0
  nextSecond : ∀ i : Fin n,
    (paths.second i.succ).positiveSites 0 = 2 * (paths.second i.castSucc).positiveSites 0

/-- Cancellation in the shared first-axis rows supplies the starting and doubling equations. -/
theorem Paths.Balanced.of_linked_rows {n : Nat} {paths : Paths n}
    (privateFirst : ∀ i, PrivateBalance (paths.first i))
    (privateSecond : ∀ i, PrivateBalance (paths.second i))
    (start : (paths.first 0).marginal (·.1) 0 + (paths.second 0).marginal (·.1) 0 = 0)
    (first : ∀ i : Fin n,
      (paths.first i.castSucc).marginal (·.1) 3 + (paths.first i.succ).marginal (·.1) 0 = 0)
    (second : ∀ i : Fin n,
      (paths.second i.castSucc).marginal (·.1) 3 + (paths.second i.succ).marginal (·.1) 0 = 0) :
    paths.Balanced := by
  have next (path : Fin (n + 1) → Fragment) (rows : ∀ i, PrivateBalance (path i))
      (i : Fin n) (cancel : (path i.castSucc).marginal (·.1) 3 +
        (path i.succ).marginal (·.1) 0 = 0) :
      (path i.succ).positiveSites 0 = 2 * (path i.castSucc).positiveSites 0 := by
    rw [(rows i.castSucc).marginal_residual.1 3, (rows i.succ).marginal_residual.1 0] at cancel
    have residual : -2 * (path i.castSucc).positiveSites 0 + (path i.succ).positiveSites 0 = 0 := by
      simpa using cancel
    omega
  refine ⟨privateFirst, privateSecond, ?_, fun i => next _ privateFirst i (first i),
    fun i => next _ privateSecond i (second i)⟩
  rw [(privateFirst 0).marginal_residual.1 0, (privateSecond 0).marginal_residual.1 0] at start
  simpa using start

private theorem doubles {n : Nat} (values : Fin (n + 1) → Int)
    (adjacent : ∀ i : Fin n, values i.succ = 2 * values i.castSucc) (depth : Fin (n + 1)) :
    values depth = (2 : Int) ^ depth.val * values 0 := by
  refine Fin.induction (by simp) ?_ depth
  intro j ih
  rw [adjacent j, ih]
  simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
  ac_rfl

/-- Internal balance doubles the counts and the shared start fixes the relative signs. -/
theorem Paths.Balanced.entries {n : Nat} {paths : Paths n} (balanced : paths.Balanced)
    (depth : Fin (n + 1)) :
    let count := (2 : Int) ^ depth.val * (paths.first 0).positiveSites 0
    (∀ p, (paths.first depth).positiveSites p = count) ∧
      (∀ q, (paths.first depth).negativeSites q = -count) ∧
      (∀ p, (paths.second depth).positiveSites p = -count) ∧
      ∀ q, (paths.second depth).negativeSites q = count := by
  dsimp
  have first := doubles (fun i => (paths.first i).positiveSites 0) balanced.nextFirst depth
  have second := doubles (fun i => (paths.second i).positiveSites 0) balanced.nextSecond depth
  have opposite : (paths.second 0).positiveSites 0 = -(paths.first 0).positiveSites 0 := by
    have start := balanced.start
    omega
  rw [opposite, Int.mul_neg] at second
  have firstEntries := (balanced.privateFirst depth).one_parameter
  have secondEntries := (balanced.privateSecond depth).one_parameter
  rw [first] at firstEntries
  rw [second] at secondEntries
  simp only [Int.neg_neg] at secondEntries
  exact ⟨firstEntries.1, firstEntries.2, secondEntries.1, secondEntries.2⟩

/-- Signed sum over admitted sites after reversing the labels on the second path. -/
def Paths.admittedTotal {n : Nat} (paths : Paths n) : Int :=
  ∑ i : Fin (n + 1), ((∑ p : Fin 4, (paths.first i).positiveSites p) +
    (∑ q : Fin 5, (paths.second i).negativeSites q))

/-- Negated signed sum over refused sites after the same label reversal.
For balanced paths with a nonnegative first anchor, this sums the refused multiplicities. -/
def Paths.refusedTotal {n : Nat} (paths : Paths n) : Int :=
  ∑ i : Fin (n + 1), (- (∑ q : Fin 5, (paths.first i).negativeSites q) -
    (∑ p : Fin 4, (paths.second i).positiveSites p))

private theorem sum_powers (n : Nat) :
    (∑ i : Fin n, (2 : Int) ^ i.val) = (2 : Int) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, pow_succ]
    omega

private theorem total_formula (n : Nat) (anchor : Int) :
    (∑ i : Fin n, (2 : Int) ^ i.val * (9 * anchor)) = 9 * ((2 : Int) ^ n - 1) * anchor := by
  rw [← Finset.sum_mul, sum_powers]
  ring

/-- Each signed total is the sum of nine doubled anchor contributions per depth.
A positive anchor gives equal positive totals on the two designated sides. -/
theorem Paths.Balanced.common_length {n : Nat} {paths : Paths n} (balanced : paths.Balanced) :
    let total := 9 * ((2 : Int) ^ (n + 1) - 1) * (paths.first 0).positiveSites 0
    paths.admittedTotal = total ∧ paths.refusedTotal = total := by
  constructor
  · rw [← total_formula]
    unfold Paths.admittedTotal
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨first, _, _, second⟩ := balanced.entries i
    simp_rw [first, second]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · rw [← total_formula]
    unfold Paths.refusedTotal
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨_, first, second, _⟩ := balanced.entries i
    simp_rw [first, second]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- The sign of the first anchor controls whether both signed totals are nonnegative. -/
theorem Paths.Balanced.totals_nonneg_iff {n : Nat} {paths : Paths n} (balanced : paths.Balanced) :
    (0 ≤ paths.admittedTotal ∧ 0 ≤ paths.refusedTotal) ↔
      0 ≤ (paths.first 0).positiveSites 0 := by
  have power : (1 : Int) < (2 : Int) ^ (n + 1) := by
    rw [pow_succ]
    have positive : 0 < (2 : Int) ^ n := Int.pow_pos (by decide)
    omega
  have factor : 0 < 9 * ((2 : Int) ^ (n + 1) - 1) := by omega
  obtain ⟨admitted, refused⟩ := balanced.common_length
  rw [admitted, refused, and_self]
  exact ⟨fun h => Int.nonneg_of_mul_nonneg_right h factor, Int.mul_nonneg factor.le⟩

end Minerva.Experiments.AdditiveCapTradeRecurrence

/--
info: 'Minerva.Experiments.AdditiveCapTradeRecurrence.PrivateBalance.of_marginals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapTradeRecurrence.PrivateBalance.of_marginals
/--
info: 'Minerva.Experiments.AdditiveCapTradeRecurrence.PrivateBalance.marginal_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapTradeRecurrence.PrivateBalance.marginal_residual

/--
info: 'Minerva.Experiments.AdditiveCapTradeRecurrence.PrivateBalance.one_parameter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapTradeRecurrence.PrivateBalance.one_parameter
/--
info: 'Minerva.Experiments.AdditiveCapTradeRecurrence.Paths.Balanced.entries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapTradeRecurrence.Paths.Balanced.entries
/--
info: 'Minerva.Experiments.AdditiveCapTradeRecurrence.Paths.Balanced.common_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapTradeRecurrence.Paths.Balanced.common_length

/--
info: 'Minerva.Experiments.AdditiveCapTradeRecurrence.Paths.Balanced.of_linked_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapTradeRecurrence.Paths.Balanced.of_linked_rows

/--
info: 'Minerva.Experiments.AdditiveCapTradeRecurrence.Paths.Balanced.totals_nonneg_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapTradeRecurrence.Paths.Balanced.totals_nonneg_iff
