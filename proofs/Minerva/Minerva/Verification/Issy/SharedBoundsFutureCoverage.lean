import Minerva.Verification.Issy.SharedBoundsFutureCapacity
import Minerva.Verification.Issy.SharedBoundsFutureWitnesses

/-! Rooted coverage of the eight-world observer, using labelled paths of actual
captured invocation returns. Logical existence does not grant native authority. -/

namespace Minerva.Verification.Issy.SharedBoundsFutureCoverage

open Aeneas Aeneas.Std issy_lifecycle bounds shared_bounds
open SharedBoundsFutureCore SharedBoundsFutureForward SharedBoundsFutureCapacity
open SharedBoundsFutureWitnesses

theorem valid_issuer_readback (source : State) :
    shared_bounds_client.issue source.val.left.pair.left source.val.left.pair.right
      source.val.right.pair.left source.val.right.pair.right source.val.allowance.remaining =
        .ok (.Ok source.val) := by
  rw [SharedBoundsGenerated.issue_complete]
  have leftOrdered : source.val.left.pair.left ≤ source.val.left.pair.right := source.property.1
  have rightOrdered : source.val.right.pair.left ≤ source.val.right.pair.right := source.property.2
  rw [if_pos leftOrdered, if_pos rightOrdered]

/-- At most the original allowance is used; abstract edges can require many calls. -/
theorem rooted_path_lift (source : State) (target : SharedBoundsFrame.World)
    (future : SharedBoundsFrame.d5Future (classify source) target) :
    ∃ next events,
      calls.Path events source next ∧ events.length ≤ credits source ∧
      classify next = target ∧ AcceptedEvents events := by
  obtain ⟨preserveP, preserveQ, capacity⟩ := abstract_capacity source target future
  let acquired := maskAdded source (SharedBoundsFrame.d5P target)
    (SharedBoundsFrame.d5Q target)
  have enough : acquired ≤ credits source := by
    have bound := capacity.trans (Nat.min_le_left (credits source) (missing source))
    change acquired + SharedBoundsFrame.d5Residual target ≤ credits source at bound
    omega
  obtain ⟨middle, acquisitionEvents, acquisitionPath, acquisitionLength, _, p, q,
    middleCredit, acquisitionsAccepted⟩ :=
    acquire_mask source (SharedBoundsFrame.d5P target) (SharedBoundsFrame.d5Q target)
      preserveP preserveQ enough
  have numericCapacity : acquired + SharedBoundsFrame.d5Residual target ≤
      min (credits source) (missing source) := capacity
  let goal := SharedBoundsBudgetArithmetic.remainingFor (credits source) (missing source)
    acquired (SharedBoundsFrame.d5Residual target)
  have canDrain : goal ≤ credits middle := by
    rw [middleCredit]
    exact remaining_after_acquisitions _ _ _ _ numericCapacity
  obtain ⟨next, drainEvents, drainPath, drainLength, sameLeft, sameRight, nextCredit,
    drainAccepted⟩ := drain_to middle goal canDrain
  have nextP : left next = SharedBoundsFrame.d5P target := by
    simpa [left, SharedBoundsGenerated.leftMembership, sameLeft] using p
  have nextQ : right next = SharedBoundsFrame.d5Q target := by
    simpa [right, SharedBoundsGenerated.rightMembership, sameRight] using q
  have nextMissing : missing next = missing source - acquired := by
    rw [missing, nextP, nextQ]
    exact missing_after_acquisitions source _ _ preserveP preserveQ
  have goalResidual := (SharedBoundsBudgetArithmetic.remainingFor_spec _ _ _ _
    numericCapacity).2.2.1
  have nextClass : classify next = target := by
    apply SharedBoundsFrameInterface.world_eq_of_d5_profile
    · exact (classify_profile next).1.trans nextP
    · exact (classify_profile next).2.1.trans nextQ
    · rw [(classify_profile next).2.2, nextCredit, nextMissing]
      exact goalResidual
  refine ⟨next, acquisitionEvents ++ drainEvents,
    acquisitionPath.append drainPath, ?_, nextClass, ?_⟩
  · rw [List.length_append, acquisitionLength, drainLength, middleCredit]
    change acquired + (credits source - acquired - goal) ≤ credits source
    omega
  · intro event member
    rcases List.mem_append.mp member with first | second
    · exact (acquisitionsAccepted event first).2
    · exact drainAccepted event second

theorem classifier_uplift : MinervaOrder.ResidualReindexing.UpLift classifier := by
  intro world future extension
  obtain ⟨next, events, path, _, image, _⟩ := rooted_path_lift world.state future.index
    ((SharedBoundsFrameInterface.finite_world_le_iff_d5Future _ _).mp extension)
  refine ⟨⟨next⟩, path.reach, ?_⟩
  cases future
  exact congrArg MinervaOrder.Intuitionistic.Finite.World.mk image

theorem forces_exact (world : World) (formula : SharedBoundsFrame.IFormula) :
    actualModel.Forces world formula ↔
      SharedBoundsFrame.finiteModel.semantic.Forces (classifier world) formula := by
  rw [actual_model_pullback]
  exact MinervaOrder.Intuitionistic.Model.forces_pullback_iff
    SharedBoundsFrame.finiteModel.semantic classifier classifier_uplift formula world

/-- This is the existing mathematical finite evaluator, not a joined Rust invocation. -/
theorem finite_evaluation_exact (source : State) (formula : SharedBoundsFrame.IFormula) :
    SharedBoundsFrame.finiteModel.evaluate formula (classify source) = true ↔
      actualModel.Forces ⟨source⟩ formula := by
  exact (SharedBoundsFrame.finiteModel.evaluate_iff_forces formula (classify source)).trans
    (forces_exact ⟨source⟩ formula).symm

/-- The actual captured observe/getter results select the same finite world. -/
theorem observed_class_exact (source : State) (view : Observation) (value : HistoricalClass)
    (observed : SharedBounds.observe source.val = .ok view)
    (classified : Observation.historical_class view = .ok value) :
    classWorld value = classify source := by
  rw [SharedBoundsGenerated.observe_exact] at observed
  have sameView := Result.ok.inj observed
  subst view
  rw [SharedBoundsGenerated.historical_class_exact] at classified
  have sameValue := Result.ok.inj classified
  rw [← sameValue]
  rfl

theorem returned_class_evaluation_exact (source : State) (view : Observation)
    (value : HistoricalClass) (observed : SharedBounds.observe source.val = .ok view)
    (classified : Observation.historical_class view = .ok value)
    (formula : SharedBoundsFrame.IFormula) :
    SharedBoundsFrame.finiteModel.evaluate formula (classWorld value) = true ↔
      actualModel.Forces ⟨source⟩ formula := by
  rw [observed_class_exact source view value observed classified]
  exact finite_evaluation_exact source formula

end Minerva.Verification.Issy.SharedBoundsFutureCoverage

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureCoverage.valid_issuer_readback' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureCoverage.valid_issuer_readback

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureCoverage.rooted_path_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureCoverage.rooted_path_lift

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureCoverage.classifier_uplift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureCoverage.classifier_uplift

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureCoverage.forces_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureCoverage.forces_exact

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureCoverage.finite_evaluation_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureCoverage.finite_evaluation_exact

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureCoverage.observed_class_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureCoverage.observed_class_exact

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureCoverage.returned_class_evaluation_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureCoverage.returned_class_evaluation_exact
