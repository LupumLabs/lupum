import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
Two continuous/numerical interfaces: exact decay of each real mode, and
conservation from paired face fluxes. These are semantic real-arithmetic
results, not theorems about RustFFT, floating-point error, or continuum limits.
-/

namespace Minerva.Navier

noncomputable def decay (rate time value : ℝ) : ℝ := Real.exp (-rate * time) * value

theorem decay_zero (rate value : ℝ) : decay rate 0 value = value := by
  simp [decay]

theorem decay_add (rate first second value : ℝ) :
    decay rate (first + second) value = decay rate second (decay rate first value) := by
  simp only [decay, mul_add, Real.exp_add]
  ring

theorem zero_mode_preserved (time value : ℝ) : decay 0 time value = value := by
  simp [decay]

/-- The same face flux enters one cell and leaves the other. A permutation
describes which cell owns the preceding face, including periodic grids. -/
theorem paired_flux_conservation {Cell : Type*} [Fintype Cell]
    (previous : Equiv.Perm Cell) (flux : Cell → ℝ) :
    (∑ cell, (flux (previous cell) - flux cell)) = 0 := by
  rw [Finset.sum_sub_distrib, Equiv.sum_comp]
  exact sub_self _

end Minerva.Navier

/-- info: 'Minerva.Navier.decay_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Navier.decay_zero
/-- info: 'Minerva.Navier.decay_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Navier.decay_add
/-- info: 'Minerva.Navier.zero_mode_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Navier.zero_mode_preserved
/-- info: 'Minerva.Navier.paired_flux_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Navier.paired_flux_conservation
