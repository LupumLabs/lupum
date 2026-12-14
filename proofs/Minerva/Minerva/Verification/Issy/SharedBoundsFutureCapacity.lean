import Minerva.Verification.Issy.SharedBoundsFutureForward
import Minerva.Verification.Issy.SharedBoundsBudgetArithmetic

/-! The residual required by an abstract future is attainable after its
selected acquisitions. Actual invocation witnesses are a separate obligation. -/

namespace Minerva.Verification.Issy.SharedBoundsFutureCapacity

open SharedBoundsFutureCore SharedBoundsFrame

theorem missing_after_acquisitions (source : State) (p q : Bool)
    (preserveP : left source = true → p = true)
    (preserveQ : right source = true → q = true) :
    (if p = false then 1 else 0) + (if q = false then 1 else 0) =
      missing source -
        ((if left source = false ∧ p = true then 1 else 0) +
         (if right source = false ∧ q = true then 1 else 0)) := by
  cases hp : left source <;> cases hq : right source <;> cases p <;> cases q <;>
    simp_all [missing]

theorem abstract_capacity (source : State) (target : SharedBoundsFrame.World)
    (future : d5Future (classify source) target) :
    (left source = true → d5P target = true) ∧
    (right source = true → d5Q target = true) ∧
    ((if left source = false ∧ d5P target = true then 1 else 0) +
      (if right source = false ∧ d5Q target = true then 1 else 0)) +
        d5Residual target ≤ min (credits source) (missing source) := by
  have profile := classify_profile source
  simpa [d5Future, d5Added, profile.1, profile.2.1, profile.2.2] using future

theorem remaining_after_acquisitions (credits missing acquired residual : Nat)
    (capacity : acquired + residual ≤ min credits missing) :
    SharedBoundsBudgetArithmetic.remainingFor credits missing acquired residual ≤
      credits - acquired := by
  obtain ⟨retained, acquisitions, _⟩ :=
    SharedBoundsBudgetArithmetic.remainingFor_spec credits missing acquired residual capacity
  have bound := capacity.trans (Nat.min_le_left credits missing)
  omega

end Minerva.Verification.Issy.SharedBoundsFutureCapacity

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureCapacity.missing_after_acquisitions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureCapacity.missing_after_acquisitions

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureCapacity.abstract_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureCapacity.abstract_capacity

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureCapacity.remaining_after_acquisitions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureCapacity.remaining_after_acquisitions
