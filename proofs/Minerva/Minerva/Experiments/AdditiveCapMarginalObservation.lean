import Minerva.Affect.Geometry.FiniteBoundary
import Minerva.Experiments.AdditiveCapCertificates
import Mathlib.Data.Fin.VecNotation

set_option warningAsError true

/-! Axis image sets forget multiplicities. Monotone probes recover the exact buckets. -/

namespace Minerva.Experiments.AdditiveCapCertificates

open Minerva.Affect.Geometry.FiniteBoundary (Fills)

variable {nx ny nz levels : Nat}

/-- The weighted contribution of one axis to the load of a compressed side. -/
def axisLoad (coordinate : Cell nx ny nz → Fin levels)
    (side : List (TradeEntry nx ny nz)) (profile : Fin levels → Int) : Int :=
  ∑ i, (Trade.marginal coordinate side i : Int) * profile i

private def stepProfile (cut : Nat) (j : Fin levels) : Int := if cut ≤ j.val then 1 else 0

private theorem stepProfile_monotone (cut : Nat) : Monotone (stepProfile (levels := levels) cut) := by
  intro i j h
  by_cases crosses : cut ≤ i.val
  · simp [stepProfile, crosses, le_trans crosses (show i.val ≤ j.val from h)]
  · by_cases later : cut ≤ j.val <;> simp [stepProfile, crosses, later]

private theorem stepProfile_sub (i j : Fin levels) :
    stepProfile i.val j - stepProfile (i.val + 1) j = if j = i then 1 else 0 := by
  by_cases same : j = i
  · subst j
    simp [stepProfile]
  · have distinct : j.val ≠ i.val := fun h => same (Fin.ext h)
    by_cases above : i.val ≤ j.val
    · have later : i.val + 1 ≤ j.val := by omega
      simp [stepProfile, same, above, later]
    · have notLater : ¬ i.val + 1 ≤ j.val := by omega
      simp [stepProfile, same, above, notLater]

private theorem axisLoad_step_sub (coordinate : Cell nx ny nz → Fin levels)
    (side : List (TradeEntry nx ny nz)) (i : Fin levels) :
    axisLoad coordinate side (stepProfile i.val) - axisLoad coordinate side (stepProfile (i.val + 1)) =
      (Trade.marginal coordinate side i : Int) := by
  unfold axisLoad
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Int.mul_sub, stepProfile_sub]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ other
    simp [other]
  · simp

/-- Equality of monotone probe loads is exactly equality of all multiplicity buckets. -/
theorem marginal_eq_iff_monotone_axisLoad_eq (coordinate : Cell nx ny nz → Fin levels)
    (left right : List (TradeEntry nx ny nz)) :
    (∀ i, Trade.marginal coordinate left i = Trade.marginal coordinate right i) ↔
      ∀ profile : Fin levels → Int, Monotone profile →
        axisLoad coordinate left profile = axisLoad coordinate right profile := by
  constructor
  · intro equal profile _
    simp [axisLoad, equal]
  · intro probes i
    have here := probes (stepProfile i.val) (stepProfile_monotone i.val)
    have later := probes (stepProfile (i.val + 1)) (stepProfile_monotone (i.val + 1))
    have buckets : (Trade.marginal coordinate left i : Int) =
        (Trade.marginal coordinate right i : Int) := by
      rw [← axisLoad_step_sub, ← axisLoad_step_sub, here, later]
    exact Int.ofNat_inj.mp buckets

private def singletonOnes : List (Cell 2 2 2) := [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
private def doubleOnes : List (Cell 2 2 2) := [(1, 1, 0), (0, 1, 1), (1, 0, 1)]
private def binaryAxis : Fin 3 → Cell 2 2 2 → Fin 2 := ![Prod.fst, (·.2.1), (·.2.2)]
private def unitSide (cells : List (Cell 2 2 2)) : List (TradeEntry 2 2 2) :=
  cells.map fun cell => ⟨cell, 1⟩

private def binaryTable : Table 2 2 2 :=
  fun cell => decide (cell.1.val + cell.2.1.val + cell.2.2.val ≤ 1)

private def binarySumCap : Cap 2 2 2 := ⟨![0, 1], ![0, 1], ![0, 1], 1⟩

/-- Equal-size exact-image fillers can disagree even for a single monotone probe. -/
theorem exact_images_do_not_imply_equal_loads :
    Fills binaryAxis (fun _ => Finset.univ) singletonOnes.toFinset ∧
      Fills binaryAxis (fun _ => Finset.univ) doubleOnes.toFinset ∧
      singletonOnes.toFinset.card = doubleOnes.toFinset.card ∧
      axisLoad (binaryAxis 0) (unitSide singletonOnes) (stepProfile 1) = 1 ∧
      axisLoad (binaryAxis 0) (unitSide doubleOnes) (stepProfile 1) = 2 := by
  unfold Fills
  decide

/-- The same two supports have opposite labels on a checked one-cap table. -/
theorem equal_images_do_not_witness_a_trade :
    checkCover binaryTable [binarySumCap] = true ∧
      (∀ cell ∈ singletonOnes, binaryTable cell = true) ∧
      (∀ cell ∈ doubleOnes, binaryTable cell = false) ∧
      (Trade.mk (unitSide singletonOnes) (unitSide doubleOnes)).check binaryTable = false := by
  decide

end Minerva.Experiments.AdditiveCapCertificates

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.marginal_eq_iff_monotone_axisLoad_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapCertificates.marginal_eq_iff_monotone_axisLoad_eq
/--
info: 'Minerva.Experiments.AdditiveCapCertificates.exact_images_do_not_imply_equal_loads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapCertificates.exact_images_do_not_imply_equal_loads
/--
info: 'Minerva.Experiments.AdditiveCapCertificates.equal_images_do_not_witness_a_trade' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapCertificates.equal_images_do_not_witness_a_trade
