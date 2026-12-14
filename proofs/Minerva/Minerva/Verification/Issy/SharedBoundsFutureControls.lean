import Minerva.Verification.Issy.SharedBoundsFutureForward

/-! Observable shared-authority controls over actual invocation reachability. -/

namespace Minerva.Verification.Issy.SharedBoundsFutureControls

open Aeneas Aeneas.Std issy_lifecycle bounds shared_bounds
open SharedBoundsFutureCore SharedBoundsFutureForward

theorem one_credit_excludes_both (source : State)
    (absentLeft : left source = false) (absentRight : right source = false)
    (one : credits source = 1) (target : State) (reachable : calls.Reach source target) :
    ¬(left target = true ∧ right target = true) := by
  have future := (SharedBoundsFrameInterface.finite_world_le_iff_d5Future _ _).mp
    (reach_le source target reachable)
  have sourceProfile := classify_profile source
  have targetProfile := classify_profile target
  intro both
  simp [SharedBoundsFrame.d5Future, SharedBoundsFrame.d5Added,
    sourceProfile.1, sourceProfile.2.1, sourceProfile.2.2,
    targetProfile.1, targetProfile.2.1, targetProfile.2.2,
    absentLeft, absentRight, both.1, both.2, one, missing] at future

theorem one_credit_forces_P_implies_not_Q (source : State)
    (absentLeft : left source = false) (absentRight : right source = false)
    (one : credits source = 1) :
    actualModel.Forces ⟨source⟩ SharedBoundsFrame.PImpliesNotQ := by
  intro via reachable p endWorld further q
  change left via.state = true at p
  change right endWorld.state = true at q
  have retained := (reach_membership via.state endWorld.state further).1 p
  exact one_credit_excludes_both source absentLeft absentRight one endWorld.state
    (reachable.trans further) ⟨retained, q⟩

theorem forcing_preserved (source target : State)
    (reachable : calls.Reach source target) (formula : SharedBoundsFrame.IFormula) :
    actualModel.Forces ⟨source⟩ formula → actualModel.Forces ⟨target⟩ formula :=
  actualModel.forces_mono formula reachable

def emptyPair (grant : U32) : State :=
  ⟨⟨⟨⟨0#u32, 0#u32⟩⟩, ⟨⟨0#u32, 0#u32⟩⟩, ⟨grant⟩⟩,
    by constructor <;> exact le_refl _⟩

def identityRequest : Request := ⟨.Left, 0#u32, 0#u32, 73#u32⟩

theorem identity_exhausts_one :
    classify (emptyPair (1#u32)) = SharedBoundsFrame.Z1 ∧
    classify (afterCall (emptyPair (1#u32)) identityRequest) = SharedBoundsFrame.Z0 ∧
    calls.Reach (emptyPair (1#u32)) (afterCall (emptyPair (1#u32)) identityRequest) :=
  ⟨by decide, by decide, actual_reach _ _⟩

theorem no_refill_future :
    ¬ calls.Reach (emptyPair (0#u32)) (emptyPair (1#u32)) := by
  intro reachable
  have future := reach_le _ _ reachable
  have forbidden : ¬((⟨classify (emptyPair (0#u32))⟩ :
      MinervaOrder.Intuitionistic.Finite.World SharedBoundsFrame.finiteFrame) ≤
        ⟨classify (emptyPair (1#u32))⟩) := by
    change ¬ Intuit.Frame.access SharedBoundsFrame.observerFrame
      (classify (emptyPair (0#u32))).val (classify (emptyPair (1#u32))).val = true
    decide
  exact forbidden future

end Minerva.Verification.Issy.SharedBoundsFutureControls

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureControls.one_credit_excludes_both' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureControls.one_credit_excludes_both

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureControls.one_credit_forces_P_implies_not_Q' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureControls.one_credit_forces_P_implies_not_Q

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureControls.forcing_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureControls.forcing_preserved

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureControls.identity_exhausts_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureControls.identity_exhausts_one

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureControls.no_refill_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureControls.no_refill_future
