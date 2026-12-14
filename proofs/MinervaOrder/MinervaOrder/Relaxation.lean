import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.NNReal.Defs
import Mathlib.Dynamics.Flow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact constant-drive relaxation

The real trajectory solves `c' = d - c`. Nonnegative elapsed time preserves
every interval containing the initial content and drive. This is a mathematical
reference, not an implementation of the exponential or an ODE solver.
-/

namespace MinervaOrder.Relaxation

open scoped NNReal

noncomputable def evolve (d t c : ℝ) : ℝ := d + (c - d) * Real.exp (-t)

@[simp] theorem evolve_zero (d c : ℝ) : evolve d 0 c = c := by
  simp [evolve]

theorem evolve_add (d s t c : ℝ) :
    evolve d (s + t) c = evolve d s (evolve d t c) := by
  simp only [evolve, neg_add, Real.exp_add]
  ring

noncomputable def realFlow (d : ℝ) : Flow ℝ ℝ where
  toFun := evolve d
  cont' := by
    change Continuous (fun p : ℝ × ℝ => d + (p.2 - d) * Real.exp (-p.1))
    fun_prop
  map_add' := evolve_add d
  map_zero' := evolve_zero d

/-- Operational durations exclude backwards evolution. -/
noncomputable def flow (d : ℝ) : Flow ℝ≥0 ℝ := (realFlow d).restrictNonneg

@[simp] theorem flow_apply (d : ℝ) (t : ℝ≥0) (c : ℝ) : flow d t c = evolve d t c := rfl

theorem hasDerivAt_evolve (d c t : ℝ) :
    HasDerivAt (fun t => evolve d t c) (d - evolve d t c) t := by
  have h : HasDerivAt (fun t : ℝ => d + (c - d) * Real.exp (-t))
      ((c - d) * (Real.exp (-t) * -1)) t :=
    (((hasDerivAt_id t).neg.exp).const_mul (c - d)).const_add d
  exact h.congr_deriv (by dsimp [evolve]; ring)

theorem isIntegralCurve (d c : ℝ) :
    IsIntegralCurve (fun t => evolve d t c) (fun _ c => d - c) :=
  hasDerivAt_evolve d c

theorem evolve_mem_Icc (d c lo hi : ℝ) (t : ℝ≥0)
    (hd : d ∈ Set.Icc lo hi) (hc : c ∈ Set.Icc lo hi) :
    evolve d t c ∈ Set.Icc lo hi := by
  have he := (Real.exp_pos (-(t : ℝ))).le
  have hle : Real.exp (-(t : ℝ)) ≤ 1 := by
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)
  constructor
  · have := mul_nonneg (sub_nonneg.mpr hc.1) he
    have := mul_nonneg (sub_nonneg.mpr hd.1) (sub_nonneg.mpr hle)
    dsimp [evolve]
    nlinarith
  · have := mul_nonneg (sub_nonneg.mpr hc.2) he
    have := mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr hle)
    dsimp [evolve]
    nlinarith

noncomputable def halfLife : ℝ≥0 := ⟨Real.log 2, (Real.log_pos (by norm_num)).le⟩

theorem halfLife_pos : 0 < halfLife := Real.log_pos (by norm_num)

theorem evolve_halfLife (d c : ℝ) : evolve d halfLife c = (c + d) / 2 := by
  change evolve d (Real.log 2) c = (c + d) / 2
  rw [evolve, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  ring

/-- info: 'MinervaOrder.Relaxation.evolve_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Relaxation.evolve_zero

/-- info: 'MinervaOrder.Relaxation.evolve_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Relaxation.evolve_add

/-- info: 'MinervaOrder.Relaxation.flow_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Relaxation.flow_apply

/-- info: 'MinervaOrder.Relaxation.hasDerivAt_evolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Relaxation.hasDerivAt_evolve

/-- info: 'MinervaOrder.Relaxation.isIntegralCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Relaxation.isIntegralCurve

/-- info: 'MinervaOrder.Relaxation.evolve_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Relaxation.evolve_mem_Icc

/-- info: 'MinervaOrder.Relaxation.halfLife_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Relaxation.halfLife_pos

/-- info: 'MinervaOrder.Relaxation.evolve_halfLife' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Relaxation.evolve_halfLife

/-- info: 'MinervaOrder.Relaxation.realFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Relaxation.realFlow

/-- info: 'MinervaOrder.Relaxation.flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Relaxation.flow

end MinervaOrder.Relaxation
