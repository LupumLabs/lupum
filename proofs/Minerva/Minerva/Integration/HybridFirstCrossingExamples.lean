import Minerva.Integration.HybridFirstCrossing
import MinervaOrder.PetriHybridAffine

/-! The affine contact profile: guard `1 - x`, threshold `0`, greatest delay `1 - x`. -/

namespace Minerva.Integration.HybridFirstCrossing.Examples

open MinervaOrder.PetriNet.Hybrid Lupum.Order
open scoped NNReal

/-- The affine contact profile reproduces its known greatest delay. -/
theorem affine_isGreatest_delay (m : Unit → ℕ) (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    IsGreatest {d | ∃ y, Affine.model.Segment m d x y} ⟨1 - x, by linarith [hx.2]⟩ := by
  have flow : FlowsAbove Affine.model (fun _ x => 1 - x) 0 := by
    intro m x
    change x < 1 ↔ 0 < 1 - x
    constructor <;> intro h <;> linarith
  refine isGreatest_delay flow ⟨?_, fun t lt => ?_⟩ fun t le => ?_
  · change 1 - (x + (1 - x)) ≤ 0
    linarith
  · change 0 < 1 - (x + (t : ℝ))
    have : (t : ℝ) < 1 - x := lt
    linarith
  · change 0 ≤ x + (t : ℝ) ∧ x + (t : ℝ) ≤ 1
    have : (t : ℝ) ≤ 1 - x := le
    constructor <;> linarith [hx.1, t.coe_nonneg]

end Minerva.Integration.HybridFirstCrossing.Examples

/-- info: 'Minerva.Integration.HybridFirstCrossing.Examples.affine_isGreatest_delay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.HybridFirstCrossing.Examples.affine_isGreatest_delay
