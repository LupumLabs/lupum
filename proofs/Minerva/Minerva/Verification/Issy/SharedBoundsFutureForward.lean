import Minerva.Verification.Issy.SharedBoundsFutureCore
import Minerva.Verification.Issy.SharedBoundsBudgetForward

/-! Every actual call preserves the classified future order. This is the
forward half of coverage, and does not by itself reflect implication. -/

namespace Minerva.Verification.Issy.SharedBoundsFutureForward

open Aeneas Aeneas.Std issy_lifecycle bounds shared_bounds
open SharedBoundsFutureCore
open SharedBoundsGenerated (complete refusalReason acceptedOwner debit)

def added (source target : State) : Nat :=
  (if left source = false ∧ left target = true then 1 else 0) +
  (if right source = false ∧ right target = true then 1 else 0)

theorem step_capacity (source target : State) (event : Event)
    (actual : calls.step source event target) :
    added source target + min (credits target) (missing target) ≤
      min (credits source) (missing source) := by
  have endpoint := actual.2.trans (congrArg Reply.owner
    (SharedBoundsGenerated.returned_exact _ _ _ actual.1))
  cases reason : refusalReason source.val event.1 with
  | some refusal =>
    have same : target = source := by
      apply Subtype.ext
      simpa [complete, reason] using endpoint
    subst target
    cases hp : left source <;> cases hq : right source <;> simp [added, hp, hq]
  | none =>
    have admitted := (SharedBoundsGenerated.reason_none_iff source.val event.1).mp reason
    have positive : 0 < credits source := by
      have nonzero : credits source ≠ 0 := by
        intro zero
        apply admitted.2.2.2
        apply UScalar.eq_of_val_eq
        simpa [credits] using zero
      omega
    have balance : credits target = credits source - 1 := by
      simpa [credits, actual.2, reason] using
        SharedBoundsGenerated.credit_exact _ _ _ actual.1
    have unchanged : right target = right source ∨ left target = left source := by
      cases hs : event.1.side
      · left
        simp [right, endpoint, complete, reason, acceptedOwner, hs,
          SharedBoundsGenerated.rightMembership]
      · right
        simp [left, endpoint, complete, reason, acceptedOwner, hs,
          SharedBoundsGenerated.leftMembership]
    have preserved := step_membership source target event actual
    have counts : added source target ≤ 1 ∧ added source target ≤ missing source ∧
        missing target = missing source - added source target := by
      cases hp : left source <;> cases hq : right source <;>
        cases hp' : left target <;> cases hq' : right target <;>
        simp_all [added, missing]
    have capacity := SharedBoundsBudgetForward.capped_capacity
      (credits source) (credits target) (missing source) (added source target)
      counts.2.1 (by omega)
    simpa [counts.2.2] using capacity

theorem step_d5 (source target : State) (event : Event)
    (actual : calls.step source event target) :
    SharedBoundsFrame.d5Future (classify source) (classify target) := by
  have sourceProfile := classify_profile source
  have targetProfile := classify_profile target
  have persistent := step_membership source target event actual
  have capacity := step_capacity source target event actual
  simpa [SharedBoundsFrame.d5Future, SharedBoundsFrame.d5Added,
    sourceProfile.1, sourceProfile.2.1, sourceProfile.2.2,
    targetProfile.1, targetProfile.2.1, targetProfile.2.2, added] using
    And.intro persistent.1 (And.intro persistent.2 capacity)

theorem step_le (source target : State) (event : Event)
    (actual : calls.step source event target) :
    (⟨classify source⟩ : MinervaOrder.Intuitionistic.Finite.World
      SharedBoundsFrame.finiteFrame) ≤ ⟨classify target⟩ :=
  (SharedBoundsFrameInterface.finite_world_le_iff_d5Future _ _).mpr
    (step_d5 source target event actual)

theorem reach_le (source target : State) (reachable : calls.Reach source target) :
    (⟨classify source⟩ : MinervaOrder.Intuitionistic.Finite.World
      SharedBoundsFrame.finiteFrame) ≤ ⟨classify target⟩ := by
  induction reachable using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_refl _
  | head move _ ih =>
    obtain ⟨event, actual⟩ := move
    exact (step_le _ _ event actual).trans ih

def classifier : World →o MinervaOrder.Intuitionistic.Finite.World
    SharedBoundsFrame.finiteFrame where
  toFun world := ⟨classify world.state⟩
  monotone' := fun _ _ extension => reach_le _ _ extension

theorem atomic_agreement (world : World) (atom : Fin 2) :
    actualModel.Forces world (.atom atom) ↔
      SharedBoundsFrame.finiteModel.semantic.Forces (classifier world) (.atom atom) := by
  have profile := classify_profile world.state
  fin_cases atom
  · change left world.state = true ↔ _
    rw [← profile.1]
    exact SharedBoundsFrameInterface.d5P_readback _
  · change right world.state = true ↔ _
    rw [← profile.2.1]
    exact SharedBoundsFrameInterface.d5Q_readback _

theorem actual_model_pullback : actualModel =
    SharedBoundsFrame.finiteModel.semantic.pullback classifier := by
  apply congrArg MinervaOrder.Intuitionistic.Model.mk
  funext atom
  ext world
  exact atomic_agreement (OrderDual.ofDual world) atom

end Minerva.Verification.Issy.SharedBoundsFutureForward

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureForward.step_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureForward.step_capacity

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureForward.step_d5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureForward.step_d5

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureForward.step_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureForward.step_le

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureForward.reach_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureForward.reach_le

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureForward.atomic_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureForward.atomic_agreement

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureForward.actual_model_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureForward.actual_model_pullback
