import MinervaOrder.PetriNet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Semiflows and the continuous relaxation

The incidence column of an action is `effect` (post minus pre). A P-semiflow
`y` annihilates each column. Its weighted marking sum is then constant along each
firing sequence, and along each relaxed solution: a real marking whose right
derivative is `∑ a, rate a t * effect N p a` for arbitrary real rates.

Nonnegative rates keep a relaxed solution in the nonnegative orthant when each
rate is zero while one of its input places is negative. A zero rate only at an
empty input place is not sufficient: `RelaxationExamples` has a solution that
leaves the orthant. First-order rates `k a * n (source a)` give a linear
generator. With one input place per action, that generator is Metzler, and its
exponential keeps the orthant and each semiflow.
-/

namespace Minerva.Petri

open MinervaOrder.PetriNet
open Finset

variable {P A : Type*}

section Semiflow

variable {R : Type*} [CommRing R] [Fintype P]

/-- `y` annihilates the incidence column of each action. -/
def Semiflow (N : Net P A) (y : P → R) : Prop :=
  ∀ a, ∑ p, y p * (effect N p a : R) = 0

/-- A ring map keeps a semiflow, for example from `ℤ` or `ℚ` weights to `ℝ`. -/
theorem Semiflow.map {S : Type*} [CommRing S] {N : Net P A} {y : P → R} (f : R →+* S)
    (flow : Semiflow N y) : Semiflow N (fun p => f (y p)) := by
  intro a
  simpa [map_sum, map_mul, map_intCast] using congrArg f (flow a)

/-- Equal total demand and production in each action make the all-ones weight a semiflow. -/
theorem total_semiflow (N : Net P A) (balanced : ∀ a, ∑ p, N.pre p a = ∑ p, N.post p a) :
    Semiflow N (fun _ => (1 : R)) := by
  intro a
  have sums := congrArg (Nat.cast : ℕ → R) (balanced a)
  push_cast at sums
  simp only [one_mul, effect, Int.cast_sub, Int.cast_natCast, sum_sub_distrib, sums, sub_self]

/-- One firing keeps the weighted sum of a semiflow. -/
theorem Semiflow.fire_invariant {N : Net P A} {y : P → R} (flow : Semiflow N y) (m : P → ℕ)
    (a : A) (enabled : Enabled N m a) :
    ∑ p, y p * (fire N m a enabled p : R) = ∑ p, y p * (m p : R) := by
  have step (p : P) : (fire N m a enabled p : R) = (m p : R) + (effect N p a : R) := by
    have cast := congrArg (Int.cast : ℤ → R) (fire_eq_add_effect N m a enabled p)
    push_cast at cast
    exact cast
  simp only [step, mul_add, sum_add_distrib, flow a, add_zero]

/-- Each firing sequence keeps the weighted sum of a semiflow. -/
theorem Semiflow.runs_invariant {N : Net P A} {y : P → R} (flow : Semiflow N y)
    {m m' : P → ℕ} {w : List A} (run : Runs N m w m') :
    ∑ p, y p * (m' p : R) = ∑ p, y p * (m p : R) := by
  induction run with
  | nil => rfl
  | cons a enabled _ ih => rw [ih, flow.fire_invariant]

end Semiflow

section Relaxed

/-- `n` solves the relaxation of `N` with `rate` on `[t₀, t₁]`. Each coordinate is
continuous there and has the right derivative `∑ a, rate a t * effect N p a`. -/
structure RelaxedSolution [Fintype A] (N : Net P A) (rate : A → ℝ → ℝ) (n : ℝ → P → ℝ)
    (t₀ t₁ : ℝ) : Prop where
  continuous : ∀ p, ContinuousOn (fun t => n t p) (Set.Icc t₀ t₁)
  derivative : ∀ t ∈ Set.Ico t₀ t₁, ∀ p,
    HasDerivWithinAt (fun t => n t p) (∑ a, rate a t * (effect N p a : ℝ)) (Set.Ici t) t

variable [Fintype A] {N : Net P A} {rate : A → ℝ → ℝ} {n : ℝ → P → ℝ} {t₀ t₁ : ℝ}

/-- A two-sided derivative at every time gives a solution on each interval. -/
theorem RelaxedSolution.of_hasDerivAt (t₀ t₁ : ℝ)
    (derivative : ∀ t p, HasDerivAt (fun t => n t p) (∑ a, rate a t * (effect N p a : ℝ)) t) :
    RelaxedSolution N rate n t₀ t₁ where
  continuous p := fun t _ => (derivative t p).continuousAt.continuousWithinAt
  derivative t _ p := (derivative t p).hasDerivWithinAt

/-- A real semiflow is constant along a relaxed solution. -/
theorem RelaxedSolution.semiflow_const [Fintype P] (solution : RelaxedSolution N rate n t₀ t₁)
    {y : P → ℝ} (flow : Semiflow N y) :
    ∀ t ∈ Set.Icc t₀ t₁, ∑ p, y p * n t p = ∑ p, y p * n t₀ p := by
  refine constant_of_has_deriv_right_zero (f := fun t => ∑ p, y p * n t p)
    (continuousOn_finsetSum _ fun p _ => continuousOn_const.mul (solution.continuous p)) ?_
  intro t ht
  have zero : ∑ p, y p * ∑ a, rate a t * (effect N p a : ℝ) = 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    simp_rw [mul_left_comm (y _) (rate a t)]
    rw [← mul_sum, flow a, mul_zero]
  rw [← zero]
  exact HasDerivWithinAt.fun_sum fun p _ => (solution.derivative t ht p).const_mul (y p)

/-- Balanced actions keep the total content of a relaxed solution. -/
theorem RelaxedSolution.total_const [Fintype P] (solution : RelaxedSolution N rate n t₀ t₁)
    (balanced : ∀ a, ∑ p, N.pre p a = ∑ p, N.post p a) :
    ∀ t ∈ Set.Icc t₀ t₁, ∑ p, n t p = ∑ p, n t₀ p := by
  intro t ht
  simpa using solution.semiflow_const (total_semiflow N balanced) t ht

/-- A function that starts nonnegative and cannot decrease while negative stays nonnegative. -/
theorem nonneg_of_right_deriv {f f' : ℝ → ℝ} (continuous : ContinuousOn f (Set.Icc t₀ t₁))
    (derivative : ∀ t ∈ Set.Ico t₀ t₁, HasDerivWithinAt f (f' t) (Set.Ici t) t)
    (start : 0 ≤ f t₀) (rising : ∀ t ∈ Set.Ico t₀ t₁, f t < 0 → 0 ≤ f' t) :
    ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ f t := by
  intro t ht
  by_contra below
  have negative := not_le.mp below
  have length : 0 < 1 + (t - t₀) := by linarith [ht.1]
  set ε := -f t / (2 * (1 + (t - t₀))) with hε
  have εpos : 0 < ε := div_pos (by linarith) (by linarith)
  have fence := image_le_of_deriv_right_lt_deriv_boundary
    (f := fun s => -f s) (f' := fun s => -f' s)
    (B := fun s => ε * (1 + (s - t₀))) (B' := fun _ => ε * 1)
    continuous.neg (fun s hs => (derivative s hs).neg)
    (by simp only [sub_self, add_zero, mul_one]; linarith)
    (fun s => (((hasDerivAt_id' s).sub_const t₀).const_add 1).const_mul ε)
    (fun s hs boundary => by
      have fenced : 0 < ε * (1 + (s - t₀)) := mul_pos εpos (by linarith [hs.1])
      have up := rising s hs (by linarith)
      linarith)
    ht
  have half : ε * (1 + (t - t₀)) = -f t / 2 := by
    rw [hε]
    field_simp
  linarith

/-- Nonnegative rates that stop while an input place is negative keep the orthant. -/
theorem RelaxedSolution.nonneg (solution : RelaxedSolution N rate n t₀ t₁)
    (rate_nonneg : ∀ t ∈ Set.Ico t₀ t₁, ∀ a, 0 ≤ rate a t)
    (consistent : ∀ t ∈ Set.Ico t₀ t₁, ∀ p a, 0 < N.pre p a → n t p < 0 → rate a t = 0)
    (start : ∀ p, 0 ≤ n t₀ p) : ∀ t ∈ Set.Icc t₀ t₁, ∀ p, 0 ≤ n t p := by
  intro t ht p
  refine nonneg_of_right_deriv (solution.continuous p) (fun s hs => solution.derivative s hs p)
    (start p) ?_ t ht
  intro s hs negative
  refine sum_nonneg fun a _ => ?_
  rcases Nat.eq_zero_or_pos (N.pre p a) with idle | consumes
  · have output : (0 : ℝ) ≤ (effect N p a : ℝ) := by simp [effect, idle]
    exact mul_nonneg (rate_nonneg s hs a) output
  · simp [consistent s hs p a consumes negative]

end Relaxed

section Metzler

variable [Fintype P]

private theorem exp_nonneg_of_positive (S : (P → ℝ) →L[ℝ] (P → ℝ))
    (positive : ∀ q : P → ℝ, (∀ i, 0 ≤ q i) → ∀ i, 0 ≤ S q i) (q : P → ℝ)
    (nonneg : ∀ i, 0 ≤ q i) : ∀ i, 0 ≤ NormedSpace.exp S q i := by
  have powers : ∀ k : ℕ, ∀ i, 0 ≤ (S ^ k) q i := by
    intro k
    induction k with
    | zero => exact nonneg
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact positive _ ih
  intro i
  let evaluation := (ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.apply ℝ (P → ℝ) q)
  rw [NormedSpace.exp_eq_tsum ℝ]
  change 0 ≤ evaluation (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • S ^ k)
  rw [evaluation.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) S)]
  refine tsum_nonneg fun k => ?_
  change 0 ≤ (k.factorial : ℝ)⁻¹ * (S ^ k) q i
  exact mul_nonneg (by positivity) (powers k i)

variable [DecidableEq P]

/-- Each off-diagonal entry `M (Pi.single j 1) i` is nonnegative. -/
def Metzler (M : (P → ℝ) →L[ℝ] (P → ℝ)) : Prop :=
  ∀ i j, i ≠ j → 0 ≤ M (Pi.single j 1) i

private theorem apply_eq_sum_single (M : (P → ℝ) →L[ℝ] (P → ℝ)) (q : P → ℝ) (i : P) :
    M q i = ∑ j, q j * M (Pi.single j 1) i := by
  conv_lhs => rw [← univ_sum_single q]
  rw [map_sum, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  have scale : Pi.single j (q j) = q j • (Pi.single j 1 : P → ℝ) := by
    ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  rw [scale, map_smul, Pi.smul_apply, smul_eq_mul]

/-- For `0 ≤ t`, the exponential of `t • M` keeps the orthant when `M` is Metzler. -/
theorem Metzler.exp_nonneg {M : (P → ℝ) →L[ℝ] (P → ℝ)} (metzler : Metzler M) {t : ℝ}
    (ht : 0 ≤ t) (q : P → ℝ) (nonneg : ∀ i, 0 ≤ q i) :
    ∀ i, 0 ≤ NormedSpace.exp (t • M) q i := by
  set c : ℝ := ∑ j, |M (Pi.single j 1) j|
  have diagonal (i : P) : 0 ≤ M (Pi.single i 1) i + c := by
    have bound : |M (Pi.single i 1) i| ≤ c :=
      single_le_sum (f := fun j => |M (Pi.single j 1) j|) (fun j _ => abs_nonneg _) (mem_univ i)
    linarith [neg_abs_le (M (Pi.single i 1) i)]
  set shifted := t • M + (t * c) • (1 : (P → ℝ) →L[ℝ] (P → ℝ))
  have positive (r : P → ℝ) (hr : ∀ i, 0 ≤ r i) : ∀ i, 0 ≤ shifted r i := by
    intro i
    have expand : shifted r i = t * (M r i + c * r i) := by
      simp only [shifted, _root_.add_apply, _root_.smul_apply, one_apply_eq_self, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [expand, apply_eq_sum_single M r i, ← add_sum_erase _ _ (mem_univ i)]
    have rest : 0 ≤ ∑ j ∈ univ.erase i, r j * M (Pi.single j 1) i :=
      sum_nonneg fun j hj => mul_nonneg (hr j) (metzler i j (ne_of_mem_erase hj).symm)
    have own := mul_nonneg (hr i) (diagonal i)
    refine mul_nonneg ht ?_
    nlinarith
  have split : t • M = (-(t * c)) • (1 : (P → ℝ) →L[ℝ] (P → ℝ)) + shifted := by
    simp only [shifted]
    module
  have commute : Commute ((-(t * c)) • (1 : (P → ℝ) →L[ℝ] (P → ℝ))) shifted :=
    (Commute.one_left shifted).smul_left _
  have scalar : NormedSpace.exp ((-(t * c)) • (1 : (P → ℝ) →L[ℝ] (P → ℝ))) =
      Real.exp (-(t * c)) • (1 : (P → ℝ) →L[ℝ] (P → ℝ)) := by
    simpa only [Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] using
      (NormedSpace.algebraMap_exp_comm (𝔸 := (P → ℝ) →L[ℝ] (P → ℝ)) (-(t * c))).symm
  intro i
  have radius := (NormedSpace.expSeries_radius_eq_top ℝ ((P → ℝ) →L[ℝ] (P → ℝ))).symm
  rw [split, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) commute
    (radius ▸ edist_lt_top _ _) (radius ▸ edist_lt_top _ _), scalar, smul_mul_assoc, one_mul]
  simp only [_root_.smul_apply, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le (exp_nonneg_of_positive shifted positive q nonneg i)

end Metzler

section FirstOrder

variable [Fintype A]

/-- The linear generator of first-order rates: action `a` runs at `k a` times the content
of `source a`. -/
noncomputable def firstOrder (N : Net P A) (k : A → ℝ) (source : A → P) :
    (P → ℝ) →L[ℝ] (P → ℝ) :=
  ∑ a, k a • (ContinuousLinearMap.proj (source a)).smulRight (fun p => (effect N p a : ℝ))

theorem firstOrder_apply (N : Net P A) (k : A → ℝ) (source : A → P) (q : P → ℝ) (p : P) :
    firstOrder N k source q p = ∑ a, k a * q (source a) * (effect N p a : ℝ) := by
  simp [firstOrder, mul_assoc]

/-- Nonnegative first-order rates with one input place per action give a Metzler generator. -/
theorem firstOrder_metzler [DecidableEq P] (N : Net P A) {k : A → ℝ} {source : A → P}
    (k_nonneg : ∀ a, 0 ≤ k a) (single_input : ∀ a p, p ≠ source a → N.pre p a = 0) :
    Metzler (firstOrder N k source) := by
  intro i j hij
  rw [firstOrder_apply]
  refine sum_nonneg fun a _ => ?_
  by_cases hs : source a = j
  · subst hs
    have output : (0 : ℝ) ≤ (effect N i a : ℝ) := by simp [effect, single_input a i hij]
    exact mul_nonneg (mul_nonneg (k_nonneg a) (by simp)) output
  · simp [hs]

variable [Fintype P]

/-- The exponential of a first-order generator solves the relaxation with its own rates. -/
theorem firstOrder_solution (N : Net P A) (k : A → ℝ) (source : A → P) (initial : P → ℝ)
    (t₀ t₁ : ℝ) :
    RelaxedSolution N
      (fun a t => k a * NormedSpace.exp (t • firstOrder N k source) initial (source a))
      (fun t => NormedSpace.exp (t • firstOrder N k source) initial) t₀ t₁ := by
  refine RelaxedSolution.of_hasDerivAt t₀ t₁ fun t p => ?_
  let evaluation : ((P → ℝ) →L[ℝ] (P → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj p).comp (ContinuousLinearMap.apply ℝ (P → ℝ) initial)
  have chain := evaluation.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (firstOrder N k source) t)
  refine chain.congr_deriv ?_
  simp only [evaluation, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.proj_apply, mul_apply_eq_comp, firstOrder_apply]

/-- A first-order exponential keeps each real semiflow at every time. -/
theorem firstOrder_semiflow (N : Net P A) (k : A → ℝ) (source : A → P) (initial : P → ℝ)
    {y : P → ℝ} (flow : Semiflow N y) (t : ℝ) :
    ∑ p, y p * NormedSpace.exp (t • firstOrder N k source) initial p =
      ∑ p, y p * initial p := by
  have origin : NormedSpace.exp ((0 : ℝ) • firstOrder N k source) initial = initial := by
    simp
  rcases le_total 0 t with ht | ht
  · have := (firstOrder_solution N k source initial 0 t).semiflow_const flow t ⟨ht, le_rfl⟩
    simpa only [origin] using this
  · have := (firstOrder_solution N k source initial t 0).semiflow_const flow 0 ⟨ht, le_rfl⟩
    simpa only [origin] using this.symm

/-- A consistent first-order exponential keeps the orthant for `0 ≤ t`. -/
theorem firstOrder_nonneg [DecidableEq P] (N : Net P A) {k : A → ℝ} {source : A → P}
    (k_nonneg : ∀ a, 0 ≤ k a) (single_input : ∀ a p, p ≠ source a → N.pre p a = 0)
    {t : ℝ} (ht : 0 ≤ t) (initial : P → ℝ) (nonneg : ∀ p, 0 ≤ initial p) :
    ∀ p, 0 ≤ NormedSpace.exp (t • firstOrder N k source) initial p :=
  (firstOrder_metzler N k_nonneg single_input).exp_nonneg ht initial nonneg

end FirstOrder

end Minerva.Petri

/-- info: 'Minerva.Petri.Semiflow.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.Semiflow.map

/-- info: 'Minerva.Petri.total_semiflow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.total_semiflow

/-- info: 'Minerva.Petri.Semiflow.fire_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.Semiflow.fire_invariant

/-- info: 'Minerva.Petri.Semiflow.runs_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.Semiflow.runs_invariant

/-- info: 'Minerva.Petri.RelaxedSolution.of_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.RelaxedSolution.of_hasDerivAt

/-- info: 'Minerva.Petri.RelaxedSolution.semiflow_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.RelaxedSolution.semiflow_const

/-- info: 'Minerva.Petri.RelaxedSolution.total_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.RelaxedSolution.total_const

/-- info: 'Minerva.Petri.nonneg_of_right_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.nonneg_of_right_deriv

/-- info: 'Minerva.Petri.RelaxedSolution.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.RelaxedSolution.nonneg

/-- info: 'Minerva.Petri.Metzler.exp_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.Metzler.exp_nonneg

/-- info: 'Minerva.Petri.firstOrder_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.firstOrder_apply

/-- info: 'Minerva.Petri.firstOrder_metzler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.firstOrder_metzler

/-- info: 'Minerva.Petri.firstOrder_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.firstOrder_solution

/-- info: 'Minerva.Petri.firstOrder_semiflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.firstOrder_semiflow

/-- info: 'Minerva.Petri.firstOrder_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.firstOrder_nonneg
