import Minerva.Verification.Issy.SharedBoundsWeightedExecution
import Minerva.Intuit.WeightedObserver.Realization

/-! The generated shared policy realizes the unit-cost observer through complete
returns. The final forcing theorem uses the existing actual-call model. Native
ownership, compiler correspondence, and issuance remain separate obligations. -/

namespace Minerva.Verification.Issy.SharedBoundsWeightedRealization

open Aeneas Aeneas.Std issy_lifecycle bounds shared_bounds
open SharedBoundsFutureCore SharedBoundsWeightedExecution
open Minerva.Intuit.WeightedObserver

private theorem present_eq_of_bits {source target : State}
    (leftEq : left source = left target) (rightEq : right source = right target) :
    present source = present target := by
  ext atom
  simp [mem_present, atoms, leftEq, rightEq]

theorem uniform : execution.Uniform unitCost := by
  intro source atom missing affordable
  have positive : 0 < credits source := by
    change 1 ≤ credits source at affordable
    omega
  have alternatives : atom = 0 ∨ atom = 1 := by omega
  rcases alternatives with rfl | rfl
  · have absent : left source = false := by
      cases bit : left source with
      | false => rfl
      | true =>
          have member : (0 : Fin 2) ∈ present source :=
            (mem_present source 0).mpr (by simp [atoms, bit])
          exact False.elim (missing member)
    obtain ⟨_, _, accepted, _, gained, _, _⟩ :=
      SharedBoundsFutureWitnesses.full_range_call source .Left positive
    let receipt := actualReceipt source (SharedBoundsFutureWitnesses.fullRangeRequest .Left)
    have decision : receipt.val.2.invocation.decision = .Accepted := accepted
    have side : receipt.val.1.side = .Left := rfl
    have acquired : SharedBoundsGenerated.leftMembership receipt.val.2.owner = true := gained
    refine ⟨receipt, actual_return source _, ?_⟩
    change effect source receipt = .acquire 0
    simp [effect, decision, side, absent, acquired]
  · have absent : right source = false := by
      cases bit : right source with
      | false => rfl
      | true =>
          have member : (1 : Fin 2) ∈ present source :=
            (mem_present source 1).mpr (by simp [atoms, bit])
          exact False.elim (missing member)
    obtain ⟨_, _, accepted, _, gained, _, _⟩ :=
      SharedBoundsFutureWitnesses.full_range_call source .Right positive
    let receipt := actualReceipt source (SharedBoundsFutureWitnesses.fullRangeRequest .Right)
    have decision : receipt.val.2.invocation.decision = .Accepted := accepted
    have side : receipt.val.1.side = .Right := rfl
    have acquired : SharedBoundsGenerated.rightMembership receipt.val.2.owner = true := gained
    refine ⟨receipt, actual_return source _, ?_⟩
    change effect source receipt = .acquire 1
    simp [effect, decision, side, absent, acquired]

theorem unitDrain : execution.UnitDrain := by
  intro source positive
  change 0 < credits source at positive
  obtain ⟨_, sameLeft, sameRight, balance, accepted, _⟩ :=
    SharedBoundsFutureWitnesses.identity_call source positive
  let receipt := actualReceipt source (SharedBoundsFutureWitnesses.identityRequest source)
  have decision : receipt.val.2.invocation.decision = .Accepted := accepted
  have side : receipt.val.1.side = .Left := rfl
  have leftEq : left (afterCall source (SharedBoundsFutureWitnesses.identityRequest source)) =
      left source := by
    simp only [left, SharedBoundsGenerated.leftMembership]
    rw [sameLeft]
  have rightEq : right (afterCall source (SharedBoundsFutureWitnesses.identityRequest source)) =
      right source := by
    simp only [right, SharedBoundsGenerated.rightMembership]
    rw [sameRight]
  have retained : SharedBoundsGenerated.leftMembership receipt.val.2.owner = left source := leftEq
  refine ⟨receipt, actual_return source _, ?_, ?_, ?_⟩
  · change effect source receipt = .neutral
    cases bit : left source <;> simp [effect, decision, side, retained, bit]
  · change present (returnedOwner receipt) = present source
    rw [show returnedOwner receipt =
      afterCall source (SharedBoundsFutureWitnesses.identityRequest source) from actual_owner source _]
    exact present_eq_of_bits leftEq rightEq
  · change credits (returnedOwner receipt) + 1 = credits source
    rw [show returnedOwner receipt =
      afterCall source (SharedBoundsFutureWitnesses.identityRequest source) from actual_owner source _]
    rw [balance]
    omega

theorem predecessorCoverage : execution.PredecessorCoverage unitCost :=
  execution.predecessor_of_unitDrain unitCost unitDrain

theorem rooted_path_lift (source : State) (target : Minerva.Intuit.WeightedObserver.World unitCost)
    (future : unitCost.classify (present source) (credits source) ≤ target) :
    ∃ next receipts, execution.calls.Path receipts source next ∧
      unitCost.classify (present next) (credits next) = target :=
  execution.rooted_path_lift unitCost covered uniform predecessorCoverage source target future

/-- Forgetting validity proofs preserves every retained request/reply pair. -/
theorem actual_rooted_path_lift (source : State)
    (target : Minerva.Intuit.WeightedObserver.World unitCost)
    (future : unitCost.classify (present source) (credits source) ≤ target) :
    ∃ next receipts, execution.calls.Path receipts source next ∧
      calls.Path (receipts.map Subtype.val) source next ∧
      unitCost.classify (present next) (credits next) = target := by
  obtain ⟨next, receipts, path, image⟩ := rooted_path_lift source target future
  exact ⟨next, receipts, path, path_forget path, image⟩

/-- Only the reachability wrapper changes; the generated state is identical. -/
def stateOrder : SharedBoundsFutureCore.World ≃o execution.World where
  toFun source := ⟨source.state⟩
  invFun source := ⟨source.state⟩
  left_inv source := by cases source; rfl
  right_inv source := by cases source; rfl
  map_rel_iff' := by
    intro source target
    exact reach_iff source.state target.state

private theorem stateOrder_uplift :
    MinervaOrder.ResidualReindexing.UpLift (OrderHomClass.toOrderHom stateOrder) := by
  intro source target future
  refine ⟨stateOrder.symm target, ?_, stateOrder.apply_symm_apply target⟩
  change execution.calls.Reach source.state target.state at future
  exact (reach_iff source.state target.state).mp future

theorem actual_model_pullback : actualModel =
    (execution.model unitCost covered).pullback (OrderHomClass.toOrderHom stateOrder) := by
  unfold actualModel Minerva.Intuit.WeightedObserver.Execution.model
    MinervaOrder.Intuitionistic.SpineFrame.model MinervaOrder.Intuitionistic.Model.pullback
  apply congrArg MinervaOrder.Intuitionistic.Model.mk
  funext atom
  apply SetLike.ext
  intro source
  change atoms atom (OrderDual.ofDual source).state ↔
    atom ∈ present (OrderDual.ofDual source).state
  exact (mem_present _ _).symm

theorem actual_forces_execution (source : SharedBoundsFutureCore.World)
    (formula : MinervaOrder.Intuitionistic.Formula (Fin 2)) :
    actualModel.Forces source formula ↔
      (execution.model unitCost covered).Forces (stateOrder source) formula := by
  rw [actual_model_pullback]
  exact MinervaOrder.Intuitionistic.Model.forces_pullback_iff
    (execution.model unitCost covered) (OrderHomClass.toOrderHom stateOrder) stateOrder_uplift formula source

/-- All formula constructors are interpreted over the existing actual-call model. -/
theorem forces_exact (source : SharedBoundsFutureCore.World)
    (formula : MinervaOrder.Intuitionistic.Formula (Fin 2)) :
    actualModel.Forces source formula ↔
      (Minerva.Intuit.WeightedObserver.model unitCost).Forces
        (unitCost.classify (present source.state) (credits source.state)) formula :=
  (actual_forces_execution source formula).trans
    (execution.forces_exact unitCost covered uniform predecessorCoverage (stateOrder source) formula)

end Minerva.Verification.Issy.SharedBoundsWeightedRealization

/-- info: 'Minerva.Verification.Issy.SharedBoundsWeightedRealization.uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsWeightedRealization.uniform

/-- info: 'Minerva.Verification.Issy.SharedBoundsWeightedRealization.unitDrain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsWeightedRealization.unitDrain

/-- info: 'Minerva.Verification.Issy.SharedBoundsWeightedRealization.predecessorCoverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsWeightedRealization.predecessorCoverage

/-- info: 'Minerva.Verification.Issy.SharedBoundsWeightedRealization.rooted_path_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsWeightedRealization.rooted_path_lift

/-- info: 'Minerva.Verification.Issy.SharedBoundsWeightedRealization.actual_rooted_path_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsWeightedRealization.actual_rooted_path_lift

/-- info: 'Minerva.Verification.Issy.SharedBoundsWeightedRealization.actual_model_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsWeightedRealization.actual_model_pullback

/-- info: 'Minerva.Verification.Issy.SharedBoundsWeightedRealization.actual_forces_execution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsWeightedRealization.actual_forces_execution

/-- info: 'Minerva.Verification.Issy.SharedBoundsWeightedRealization.forces_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsWeightedRealization.forces_exact
