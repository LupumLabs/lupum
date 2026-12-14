import Minerva.Transition.AffineCertificate

/-! Opt-in separating controls. Every numerical certificate is checked by the
actual decidable predicate; the counterexamples quantify over whole operations. -/

namespace Minerva.Transition.AffineCertificate.Examples

open MinervaOrder.Spine
open scoped Matrix

private abbrev offsetMachine : Machine where
  modes := 2
  edges := 1
  source := fun _ => 0
  target := fun _ => 1
  stateDim := fun mode => if mode.val = 0 then 2 else 1
  summaryDim := fun mode => if mode.val = 0 then 1 else 2
  observedDim := fun mode => if mode.val = 0 then 1 else 2
  A := fun _ => Matrix.of fun _ column => if column.val = 0 then 2 else 0
  b := fun _ _ => 3
  L := fun mode => Matrix.of fun row column =>
    if mode.val = 0 then (if column.val = 0 then 1 else 0)
    else if row.val = 0 then 1 else 2
  l := fun mode row => if mode.val = 0 then 5 else if row.val = 0 then 7 else 11
  C := fun mode => Matrix.of fun row column =>
    if mode.val = 0 then (if column.val = 0 then 3 else 0)
    else if row.val = 0 then 4 else 5
  d := fun mode row => if mode.val = 0 then 13 else if row.val = 0 then 17 else 19

private abbrev offsetObservation : ObservationData offsetMachine where
  residualDim := fun mode => if mode.val = 0 then 1 else 2
  H := fun mode => Matrix.of fun _ column => if mode.val = 0 ∧ column.val ≠ 0 then 0 else 1
  F := fun _ => Matrix.of fun _ column => if column.val = 0 then 1 else 0
  D := fun mode => Matrix.of fun row column =>
    if mode.val = 0 then 3 else if row.val = column.val then (if row.val = 0 then 4 else 5) else 0
  B := fun _ => Matrix.of fun _ _ => 2

private abbrev offsetLiteral : LiteralData offsetMachine where
  K := fun _ => Matrix.of fun row _ => if row.val = 0 then 2 else 4

private abbrev offsetPath : Execution offsetMachine.control 0 1 :=
  .cons 0 ⟨rfl, rfl⟩ (.nil 1)

private abbrev offsetStart : Vec (offsetMachine.stateDim 0) :=
  fun index => if index.val = 0 then 2 else 100

theorem unequal_dimensions_and_offsets :
    offsetMachine.stateDim 0 = 2 ∧ offsetMachine.stateDim 1 = 1 ∧
    offsetMachine.observedDim 0 = 1 ∧ offsetMachine.observedDim 1 = 2 ∧
    offsetObservation.check = true ∧ offsetLiteral.check = true := by decide +kernel

theorem offset_path_is_canonical : offsetMachine.control.Path offsetPath.word 0 1 :=
  offsetPath.path

theorem offsets_actual_execution :
    offsetObservation.run offsetPath
      (offsetObservation.init 0 (offsetMachine.summary 0 offsetStart)) = (fun _ => 7) ∧
    offsetMachine.run offsetPath offsetStart = (fun _ => 7) ∧
    offsetObservation.observe 1 (fun _ => 7) = (fun index => if index.val = 0 then 45 else 54) := by
  decide +kernel

theorem offsets_future_observation :
    offsetObservation.observe 1 (offsetObservation.run offsetPath
      (offsetObservation.init 0 (offsetMachine.summary 0 offsetStart))) =
    offsetMachine.observe 1 (offsetMachine.run offsetPath offsetStart) :=
  offsetObservation.future_observation ((offsetObservation.check_eq_true).mp (by decide +kernel)) _ _

theorem empty_path_observation :
    offsetObservation.observe 0 (offsetObservation.run (.nil 0)
      (offsetObservation.init 0 (offsetMachine.summary 0 offsetStart))) =
    offsetMachine.observe 0 offsetStart :=
  offsetObservation.future_observation ((offsetObservation.check_eq_true).mp (by decide +kernel)) _ _

theorem literal_exact_image_with_offsets :
    offsetLiteral.imageStep ((offsetLiteral.check_eq_true).mp (by decide +kernel)) 0
      (offsetMachine.toImage 0 offsetStart) =
    offsetMachine.toImage 1 (fun _ => 7) := by
  have updated : offsetMachine.update 0 offsetStart = (fun _ => 7) := by decide +kernel
  rw [← updated]
  exact offsetLiteral.imageStep_toImage _ _ _

private abbrev alternateObservation : ObservationData offsetMachine :=
  { offsetObservation with D := fun mode => Matrix.of fun row column =>
      if mode.val = 0 then 3 else if row.val ≠ column.val then (if row.val = 0 then 4 else 5) else 0 }

private abbrev offImage : Vec (offsetObservation.residualDim 1) :=
  fun index => if index.val = 0 then 0 else 1

/-- Redundant H is valid but its ambient residual space contains unrepresented states. -/
theorem redundant_H_not_surjective :
    ¬ ∃ state, offsetObservation.H 1 *ᵥ state = offImage := by
  rintro ⟨state, equal⟩
  have first := congrFun equal 0
  have second := congrFun equal 1
  have same : (offsetObservation.H 1 *ᵥ state) 0 = (offsetObservation.H 1 *ᵥ state) 1 := rfl
  rw [first, second] at same
  exact (by decide +kernel : offImage 0 ≠ offImage 1) same

/-- Two accepted certificates can disagree off image; neither promises ambient equivalence. -/
theorem off_image_observation_can_differ :
    alternateObservation.check = true ∧
    offsetObservation.observe 1 offImage ≠ alternateObservation.observe 1 offImage := by decide +kernel

private abbrev zeroMachine : Machine where
  modes := 1
  edges := 1
  source := fun _ => 0
  target := fun _ => 0
  stateDim := fun _ => 1
  summaryDim := fun _ => 0
  observedDim := fun _ => 1
  A := fun _ => Matrix.of fun _ _ => 2
  b := fun _ _ => 3
  L := fun _ => Matrix.of fun index => Fin.elim0 index
  l := fun _ index => Fin.elim0 index
  C := fun _ => 0
  d := fun _ _ => 17

private abbrev zeroObservation : ObservationData zeroMachine where
  residualDim := fun _ => 0
  H := fun _ => Matrix.of fun index => Fin.elim0 index
  F := fun _ => Matrix.of fun index => Fin.elim0 index
  D := fun _ => Matrix.of fun _ index => Fin.elim0 index
  B := fun _ => Matrix.of fun index => Fin.elim0 index

theorem zero_residual_accepted : zeroObservation.check = true := by decide +kernel

theorem zero_residual_all_paths {first last : zeroMachine.Mode}
    (execution : Execution zeroMachine.control first last)
    (state : Vec (zeroMachine.stateDim first)) :
    zeroObservation.observe last (zeroObservation.run execution
      (zeroObservation.init first (zeroMachine.summary first state))) = (fun _ => 17) := by
  rw [zeroObservation.future_observation ((zeroObservation.check_eq_true).mp (by decide +kernel))]
  simp only [Machine.observe, zeroMachine, Matrix.zero_mulVec, zero_add]

private abbrev separationMachine : Machine where
  modes := 1
  edges := 1
  source := fun _ => 0
  target := fun _ => 0
  stateDim := fun _ => 3
  summaryDim := fun _ => 2
  observedDim := fun _ => 1
  A := fun _ => Matrix.of fun row column =>
    if (row.val = 0 ∧ column.val = 0) ∨ (row.val ≠ 0 ∧ column.val = 2) then 1 else 0
  b := fun _ => 0
  L := fun _ => Matrix.of fun row column => if row.val = column.val then 1 else 0
  l := fun _ => 0
  C := fun _ => Matrix.of fun _ column => if column.val = 0 then 1 else 0
  d := fun _ => 0

private abbrev separationObservation : ObservationData separationMachine where
  residualDim := fun _ => 1
  H := fun _ => Matrix.of fun _ column => if column.val = 0 then 1 else 0
  F := fun _ => Matrix.of fun _ column => if column.val = 0 then 1 else 0
  D := fun _ => 1
  B := fun _ => 1

private abbrev separationLeft : Vec 3 := fun _ => 0

private abbrev separationRight : Vec 3 := fun index => if index.val = 2 then 1 else 0

theorem observation_without_literal_descent : separationObservation.check = true := by decide +kernel

theorem no_submitted_next_operation :
    ¬ ∃ next : Vec 2 → Vec 2, ∀ state,
      next (separationMachine.summary 0 state) =
        separationMachine.summary 0 (separationMachine.update 0 state) := by
  rintro ⟨next, correct⟩
  have same : separationMachine.summary 0 separationLeft =
      separationMachine.summary 0 separationRight := by decide +kernel
  have equal := (correct separationLeft).symm.trans
    ((congrArg next same).trans (correct separationRight))
  exact (by decide +kernel : separationMachine.summary 0 (separationMachine.update 0 separationLeft) ≠
    separationMachine.summary 0 (separationMachine.update 0 separationRight)) equal

theorem no_submitted_literal_certificate :
    ¬ ∃ data : LiteralData separationMachine, data.Valid := by
  rintro ⟨data, valid⟩
  exact no_submitted_next_operation ⟨data.step 0, data.step_summary valid 0⟩

private abbrev badObservation : ObservationData separationMachine :=
  { separationObservation with B := fun _ => Matrix.of fun _ _ => 2 }

theorem bad_certificate_rejected : badObservation.check = false ∧ ¬ badObservation.Valid := by decide +kernel

private abbrev insufficientMachine : Machine :=
  { separationMachine with
    summaryDim := fun _ => 1
    L := fun _ => Matrix.of fun _ column => if column.val = 1 then 1 else 0
    l := fun _ => 0 }

private abbrev fullRefinement : RefinementData insufficientMachine where
  returnedDim := insufficientMachine.stateDim
  R := fun _ => 1
  r := fun _ => 0
  P := insufficientMachine.L
  p := insufficientMachine.l

private abbrev refinedObservation : ObservationData fullRefinement.returned where
  residualDim := insufficientMachine.stateDim
  H := fun _ => Matrix.of fun row column => if row.val = column.val then 1 else 0
  F := fun _ => Matrix.of fun row column => if row.val = column.val then 1 else 0
  D := insufficientMachine.C
  B := insufficientMachine.A

private abbrev refinedLiteral : LiteralData fullRefinement.returned where
  K := insufficientMachine.A

theorem valid_returned_refinement :
    fullRefinement.check = true ∧ refinedObservation.check = true ∧ refinedLiteral.check = true := by
  decide +kernel

theorem returned_factor_actual (state : Vec 3) :
    insufficientMachine.summary 0 state =
      fullRefinement.project 0 (fullRefinement.returned.summary (0 : insufficientMachine.Mode) state) :=
  fullRefinement.factor ((fullRefinement.check_eq_true).mp (by decide +kernel)) _ _

/-- Returned observation evidence uses the original admitted paths and source execution. -/
theorem returned_refinement_future {first last : insufficientMachine.Mode}
    (execution : Execution insufficientMachine.control first last) (state : Vec 3) :
    refinedObservation.observe last (refinedObservation.run execution
      (refinedObservation.init first (fullRefinement.returned.summary first state))) =
    insufficientMachine.observe last (insufficientMachine.run execution state) := by
  rw [refinedObservation.future_observation
    ((refinedObservation.check_eq_true).mp (by decide +kernel))]
  change insufficientMachine.observe last (fullRefinement.returned.run execution state) = _
  rw [fullRefinement.run_returned]

private abbrev insufficientLeft : Vec 3 := fun _ => 0

private abbrev insufficientRight : Vec 3 := fun index => if index.val = 0 then 1 else 0

theorem original_summary_insufficient :
    insufficientMachine.summary 0 insufficientLeft = insufficientMachine.summary 0 insufficientRight ∧
    insufficientMachine.observe 0 insufficientLeft ≠ insufficientMachine.observe 0 insufficientRight := by
  decide +kernel

/-- Valid refinement does not manufacture observation evidence for the submitted q. -/
theorem no_original_observation_certificate :
    ¬ ∃ data : ObservationData insufficientMachine, data.Valid := by
  rintro ⟨data, valid⟩
  exact original_summary_insufficient.2
    (data.equal_summary_future valid (.nil 0) _ _ original_summary_insufficient.1)

end Minerva.Transition.AffineCertificate.Examples

/-- info: 'Minerva.Transition.AffineCertificate.Examples.unequal_dimensions_and_offsets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Examples.unequal_dimensions_and_offsets

/-- info: 'Minerva.Transition.AffineCertificate.Examples.offset_path_is_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Examples.offset_path_is_canonical

/-- info: 'Minerva.Transition.AffineCertificate.Examples.offsets_actual_execution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Examples.offsets_actual_execution

/-- info: 'Minerva.Transition.AffineCertificate.Examples.offsets_future_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Examples.offsets_future_observation

/-- info: 'Minerva.Transition.AffineCertificate.Examples.empty_path_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Examples.empty_path_observation

/-- info: 'Minerva.Transition.AffineCertificate.Examples.literal_exact_image_with_offsets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Examples.literal_exact_image_with_offsets

/-- info: 'Minerva.Transition.AffineCertificate.Examples.redundant_H_not_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Examples.redundant_H_not_surjective

/-- info: 'Minerva.Transition.AffineCertificate.Examples.off_image_observation_can_differ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Examples.off_image_observation_can_differ

/-- info: 'Minerva.Transition.AffineCertificate.Examples.zero_residual_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Examples.zero_residual_accepted

/-- info: 'Minerva.Transition.AffineCertificate.Examples.zero_residual_all_paths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Examples.zero_residual_all_paths

/-- info: 'Minerva.Transition.AffineCertificate.Examples.observation_without_literal_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Examples.observation_without_literal_descent

/-- info: 'Minerva.Transition.AffineCertificate.Examples.no_submitted_next_operation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Examples.no_submitted_next_operation

/-- info: 'Minerva.Transition.AffineCertificate.Examples.no_submitted_literal_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Examples.no_submitted_literal_certificate

/-- info: 'Minerva.Transition.AffineCertificate.Examples.bad_certificate_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Examples.bad_certificate_rejected

/-- info: 'Minerva.Transition.AffineCertificate.Examples.valid_returned_refinement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Examples.valid_returned_refinement

/-- info: 'Minerva.Transition.AffineCertificate.Examples.returned_factor_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Examples.returned_factor_actual

/-- info: 'Minerva.Transition.AffineCertificate.Examples.returned_refinement_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Examples.returned_refinement_future

/-- info: 'Minerva.Transition.AffineCertificate.Examples.original_summary_insufficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Examples.original_summary_insufficient

/-- info: 'Minerva.Transition.AffineCertificate.Examples.no_original_observation_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Examples.no_original_observation_certificate
