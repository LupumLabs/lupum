import Minerva.Verification.VavTelescopeChargingSuccessExecution

/-! Actual helper-return controls, with exact configuration contacts. -/

namespace Minerva.Verification.VavTelescopeChargingSuccessExecution.Controls

open Aeneas
open Aeneas.Std hiding lift
open Result vav_core Vav.TelescopeSubstitution
open Quiver Minerva.Transition
open Lupum.Order.PathCoefficients Lupum.Order.SuccessExecution
open Minerva.Integration.SuccessExecution
open Minerva.Verification.VavTelescopeCharging
open scoped Minerva.Verification.VavTelescopeChargingSuccessExecution

private def empty : Terms := ⟨[], by simp⟩
private def free : Terms := ⟨[.Literal (.Boolean true)], by scalar_tac⟩
private def vector2 : alloc.vec.Vec Bool := ⟨[true, false], by scalar_tac⟩
private def lengthTwo : Terms := ⟨[.Literal (.Vector vector2)], by scalar_tac⟩

theorem empty_and_zero_cost_success (allowance : Usize) :
    quiver_charging.charge_literal_entries empty allowance = ok (.Ok allowance) ∧
      quiver_charging.charge_literal_entries free allowance = ok (.Ok allowance) := by
  constructor <;> rw [charge_literal_entries_iff] <;>
    simp [Model.Spending, Model.prefixCost, Model.literalCost, Model.valueCost, empty, free]

/-- Equal endpoint states still retain both successive occurrences. -/
theorem zero_cost_retains_two_positions (allowance : Usize) :
    ∃ returned : quiver_charging.charge_literal_entries free allowance = ok (.Ok allowance),
      (lift (recordTwo free allowance allowance allowance returned returned)).length = 2 ∧
      occurrences (erasePath (lift (recordTwo free allowance allowance allowance returned returned))) =
        [⟨free, free, .literalEntries free⟩, ⟨free, free, .literalEntries free⟩] ∧
      wordSum (scalarTransport (R := ℤ) (M := ℤ))
        (differential (scalarTransport (R := ℤ) (M := ℤ)) allowanceObservation)
        (lift (recordTwo free allowance allowance allowance returned returned)) = 0 := by
  have returned := (empty_and_zero_cost_success allowance).2
  refine ⟨returned, rfl, recordTwo_trace free allowance allowance allowance returned returned, ?_⟩
  rw [recordTwo_observation]
  simp [Model.prefixCost, Model.literalCost, Model.valueCost, free]

theorem exact_exhaustion :
    ∃ returned : quiver_charging.charge_literal_entries lengthTwo 2#usize = ok (.Ok 0#usize),
      (differential (scalarTransport (R := ℤ) (M := ℤ)) allowanceObservation)
        (configuration lengthTwo 2#usize) (configuration lengthTwo 0#usize)
        (chargeEdge lengthTwo 2#usize 0#usize returned) = -2 := by
  have returned : quiver_charging.charge_literal_entries lengthTwo 2#usize = ok (.Ok 0#usize) := by
    rw [charge_literal_entries_iff]
    simp [Model.Spending, Model.prefixCost, Model.literalCost, Model.valueCost, lengthTwo, vector2]
  refine ⟨returned, ?_⟩
  rw [scalar_differential_apply]
  rfl

theorem two_length_two_calls_budget_four :
    ∃ first : quiver_charging.charge_literal_entries lengthTwo 4#usize = ok (.Ok 2#usize),
    ∃ second : quiver_charging.charge_literal_entries lengthTwo 2#usize = ok (.Ok 0#usize),
      (lift (recordTwo lengthTwo 4#usize 2#usize 0#usize first second)).length = 2 ∧
      occurrences (erasePath (lift (recordTwo lengthTwo 4#usize 2#usize 0#usize first second))) =
        [⟨lengthTwo, lengthTwo, .literalEntries lengthTwo⟩,
          ⟨lengthTwo, lengthTwo, .literalEntries lengthTwo⟩] ∧
      wordSum (scalarTransport (R := ℤ) (M := ℤ))
        (differential (scalarTransport (R := ℤ) (M := ℤ)) allowanceObservation)
        (lift (recordTwo lengthTwo 4#usize 2#usize 0#usize first second)) = -4 := by
  have first : quiver_charging.charge_literal_entries lengthTwo 4#usize = ok (.Ok 2#usize) := by
    rw [charge_literal_entries_iff]
    simp [Model.Spending, Model.prefixCost, Model.literalCost, Model.valueCost, lengthTwo, vector2]
  have second : quiver_charging.charge_literal_entries lengthTwo 2#usize = ok (.Ok 0#usize) := by
    rw [charge_literal_entries_iff]
    simp [Model.Spending, Model.prefixCost, Model.literalCost, Model.valueCost, lengthTwo, vector2]
  refine ⟨first, second, rfl, recordTwo_trace lengthTwo 4#usize 2#usize 0#usize first second, ?_⟩
  rw [recordTwo_observation]
  simp [Model.prefixCost, Model.literalCost, Model.valueCost, lengthTwo, vector2]

theorem budget_three_second_refusal :
    quiver_charging.charge_literal_entries lengthTwo 3#usize = ok (.Ok 1#usize) ∧
      quiver_charging.charge_literal_entries lengthTwo 1#usize =
        ok (.Err (.Entries 0#usize 2#usize 1#usize)) ∧
      (¬ ∃ middle remaining,
        quiver_charging.charge_literal_entries lengthTwo 3#usize = ok (.Ok middle) ∧
        quiver_charging.charge_literal_entries lengthTwo middle = ok (.Ok remaining)) ∧
      ∀ last : Configuration, ¬ Nonempty (configuration lengthTwo 1#usize ⟶ last) := by
  have first : quiver_charging.charge_literal_entries lengthTwo 3#usize = ok (.Ok 1#usize) := by
    rw [charge_literal_entries_iff]
    simp [Model.Spending, Model.prefixCost, Model.literalCost, Model.valueCost, lengthTwo, vector2]
  have refused : quiver_charging.charge_literal_entries lengthTwo 1#usize =
      ok (.Err (.Entries 0#usize 2#usize 1#usize)) := by
    rw [charge_literal_entries_iff]
    simp [Model.Spending, Model.prefixCost, Model.literalCost, Model.valueCost, lengthTwo, vector2]
    apply UScalar.eq_of_val_eq
    rfl
  refine ⟨first, refused, ?_, refusal_no_success lengthTwo 1#usize _ refused⟩
  rw [two_call_domain_iff]
  simp [Model.prefixCost, Model.literalCost, Model.valueCost, lengthTwo, vector2]

theorem changed_terms_frame_rejected : ¬ Nonempty (empty ⟶ lengthTwo) := by
  apply changed_terms_no_arrow
  intro same
  have values := congrArg (fun terms : Terms => terms.val) same
  simp [empty, lengthTwo] at values

/-- A receipt for allowance four cannot be reused at the actual residual two. -/
theorem incorrect_intermediate_allowance_rejected :
    quiver_charging.charge_literal_entries lengthTwo 4#usize = ok (.Ok 2#usize) ∧
      (¬ Nonempty (configuration lengthTwo 2#usize ⟶ configuration lengthTwo 2#usize)) ∧
      configuration lengthTwo 2#usize ≠ configuration lengthTwo 4#usize := by
  have first : quiver_charging.charge_literal_entries lengthTwo 4#usize = ok (.Ok 2#usize) := by
    rw [charge_literal_entries_iff]
    simp [Model.Spending, Model.prefixCost, Model.literalCost, Model.valueCost, lengthTwo, vector2]
  refine ⟨first, ?_, ?_⟩
  · rintro ⟨event⟩
    have returned : quiver_charging.charge_literal_entries lengthTwo 2#usize = ok (.Ok 2#usize) :=
      event.property
    have accounted := (charge_literal_entries_remaining lengthTwo 2#usize 2#usize returned).1
    norm_num [Model.prefixCost, Model.literalCost, Model.valueCost, lengthTwo, vector2] at accounted
  · intro same
    have values := congrArg (fun value : Configuration => value.value.val) same
    norm_num [configuration] at values

end Minerva.Verification.VavTelescopeChargingSuccessExecution.Controls

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.Controls.empty_and_zero_cost_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.Controls.empty_and_zero_cost_success

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.Controls.zero_cost_retains_two_positions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.Controls.zero_cost_retains_two_positions

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.Controls.exact_exhaustion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.Controls.exact_exhaustion

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.Controls.two_length_two_calls_budget_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.Controls.two_length_two_calls_budget_four

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.Controls.budget_three_second_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.Controls.budget_three_second_refusal

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.Controls.changed_terms_frame_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.Controls.changed_terms_frame_rejected

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.Controls.incorrect_intermediate_allowance_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.Controls.incorrect_intermediate_allowance_rejected
