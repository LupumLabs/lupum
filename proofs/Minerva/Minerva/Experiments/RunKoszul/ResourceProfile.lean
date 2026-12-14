import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Order.Lattice

/-!
# Signed prefix profiles for two resources

A charge is an exact pair of signed integers. A profile includes the empty
prefix, so its peak is nonnegative even when the total is negative. All
bounds in this module are upper bounds.
-/

namespace Minerva.Experiments.RunKoszul.ResourceCredit

abbrev Load := Int × Int

def prefixLoad (charges : List Load) (i : Nat) : Load := (charges.take i).sum

def peak : List Load → Load
  | [] => 0
  | charge :: rest => 0 ⊔ (charge + peak rest)

structure PrefixPoint where
  activation : Load
  load : Load
  deriving DecidableEq

/-- A caller using the point as a named witness must also check the index bound. -/
def prefixPoint (charges : List Load) (i : Nat) : PrefixPoint :=
  ⟨peak (charges.take i), prefixLoad charges i⟩

theorem peak_nonnegative (charges : List Load) : 0 ≤ peak charges := by
  cases charges with
  | nil => exact le_rfl
  | cons _ _ => exact le_sup_left

theorem add_sup_load (a b c : Load) : a + (b ⊔ c) = (a + b) ⊔ (a + c) := by
  apply Prod.ext
  · change a.1 + max b.1 c.1 = max (a.1 + b.1) (a.1 + c.1)
    omega
  · change a.2 + max b.2 c.2 = max (a.2 + b.2) (a.2 + c.2)
    omega

theorem peak_append (left right : List Load) :
    peak (left ++ right) = peak left ⊔ (left.sum + peak right) := by
  induction left with
  | nil => simpa [peak] using (sup_eq_right.mpr (peak_nonnegative right)).symm
  | cons charge rest ih =>
    simp only [List.cons_append, peak, ih, List.sum_cons, add_sup_load, sup_assoc, add_assoc]

theorem add_le_iff_le_sub {a b c : Load} : a + b ≤ c ↔ b ≤ c - a := by
  change (a.1 + b.1 ≤ c.1 ∧ a.2 + b.2 ≤ c.2) ↔
    (b.1 ≤ c.1 - a.1 ∧ b.2 ≤ c.2 - a.2)
  omega

/-- A running peak gives exactly the simultaneous upper bound on all prefixes. -/
theorem peak_le_iff_prefix {charges : List Load} {cap : Load} :
    peak charges ≤ cap ↔ ∀ i ≤ charges.length, prefixLoad charges i ≤ cap := by
  induction charges generalizing cap with
  | nil =>
    constructor
    · intro fits i _
      simpa [peak, prefixLoad] using fits
    · intro fits
      exact fits 0 (by simp)
  | cons charge rest ih =>
    rw [peak, sup_le_iff, add_le_iff_le_sub, ih]
    constructor
    · rintro ⟨start, later⟩ i bound
      cases i with
      | zero => exact start
      | succ i =>
        apply add_le_iff_le_sub.mpr
        exact later i (by simpa using bound)
    · intro fits
      refine ⟨fits 0 (by simp), ?_⟩
      intro i bound
      apply add_le_iff_le_sub.mp
      exact fits (i + 1) (by simpa using Nat.succ_le_succ bound)

theorem prefixLoad_le_peak (charges : List Load) {i : Nat} (bound : i ≤ charges.length) :
    prefixLoad charges i ≤ peak charges :=
  (peak_le_iff_prefix.mp le_rfl) i bound

/-- info: 'Minerva.Experiments.RunKoszul.ResourceCredit.peak_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms peak_append

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.peak_le_iff_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms peak_le_iff_prefix

end Minerva.Experiments.RunKoszul.ResourceCredit
