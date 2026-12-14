import Minerva.Verification.VavTelescopeCharging

/-! Actual-return controls for raw literal-entry charging. No context or owner
interpretation follows from these numeric results. -/
namespace Minerva.Verification.VavTelescopeCharging.Controls
open Aeneas Aeneas.Std Result vav_core Vav.TelescopeSubstitution

private def largest : Usize := Usize.ofNatCore Usize.max (by scalar_tac)
private def empty : Slice telescope.substitution.Term := ⟨[], by simp⟩
private def vector0 : alloc.vec.Vec Bool := ⟨[], by simp⟩
private def vector1 : alloc.vec.Vec Bool := ⟨[true], by scalar_tac⟩
private def vector2 : alloc.vec.Vec Bool := ⟨[true, false], by scalar_tac⟩
private def vector3 : alloc.vec.Vec Bool := ⟨[false, true, false], by scalar_tac⟩
private def freeFields : Slice telescope.substitution.Term :=
  ⟨[.Literal (.Vector vector0), .Literal (.Boolean false),
    .Literal (.Length largest), .Parameter largest], by scalar_tac⟩
private def repeated : Slice telescope.substitution.Term :=
  ⟨[.Literal (.Vector vector2), .Literal (.Vector vector2)], by scalar_tac⟩
private def mixed : Slice telescope.substitution.Term :=
  ⟨[.Literal (.Boolean true), .Literal (.Vector vector2), .Parameter largest,
    .Literal (.Vector vector0), .Literal (.Length largest),
    .Literal (.Vector vector3), .Literal (.Vector vector1)], by scalar_tac⟩

/-- Empty input preserves every allowance through the actual public caller. -/
theorem empty_preserves_allowance (allowance : Usize) :
    charge_telescope_literal_entries empty allowance = ok (.Ok allowance) := by
  rw [charge_telescope_literal_entries_eq, charge_literal_entries_iff]
  simp [Model.Spending, Model.prefixCost, empty]

/-- Scalars, empty vectors and unchecked parameter indices charge zero entries. -/
theorem raw_zero_cost_fields_preserve_allowance (allowance : Usize) :
    charge_telescope_literal_entries freeFields allowance = ok (.Ok allowance) := by
  rw [charge_telescope_literal_entries_eq, charge_literal_entries_iff]
  simp [Model.Spending, Model.prefixCost, Model.literalCost, Model.valueCost, freeFields, vector0]

/-- Repeated equal vector values are charged per occurrence. -/
theorem repeated_literals_share_one_allowance :
    charge_telescope_literal_entries repeated 4#usize = ok (.Ok 0#usize) ∧
    charge_telescope_literal_entries repeated 3#usize = ok (.Err (.Entries 1#usize 2#usize 1#usize)) := by
  constructor <;> rw [charge_telescope_literal_entries_eq, charge_literal_entries_iff] <;>
    simp [Model.Spending, Model.prefixCost, Model.literalCost, Model.valueCost, repeated, vector2]
  apply UScalar.eq_of_val_eq
  rfl

/-- Complete charging accepts both exact exhaustion and a positive residual. -/
theorem mixed_success_retains_exact_remainder :
    charge_telescope_literal_entries mixed 6#usize = ok (.Ok 0#usize) ∧
    charge_telescope_literal_entries mixed 9#usize = ok (.Ok 3#usize) := by
  constructor <;> rw [charge_telescope_literal_entries_eq, charge_literal_entries_iff] <;>
    simp [Model.Spending, Model.prefixCost, Model.literalCost, Model.valueCost,
      mixed, vector0, vector1, vector2, vector3]

/-- Every failure threshold retains its first field, complete cost and prefix remainder. -/
theorem mixed_refusal_thresholds_retain_payload :
    charge_telescope_literal_entries mixed 0#usize = ok (.Err (.Entries 1#usize 2#usize 0#usize)) ∧
    charge_telescope_literal_entries mixed 1#usize = ok (.Err (.Entries 1#usize 2#usize 1#usize)) ∧
    charge_telescope_literal_entries mixed 2#usize = ok (.Err (.Entries 5#usize 3#usize 0#usize)) ∧
    charge_telescope_literal_entries mixed 3#usize = ok (.Err (.Entries 5#usize 3#usize 1#usize)) ∧
    charge_telescope_literal_entries mixed 4#usize = ok (.Err (.Entries 5#usize 3#usize 2#usize)) ∧
    charge_telescope_literal_entries mixed 5#usize = ok (.Err (.Entries 6#usize 1#usize 0#usize)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [charge_telescope_literal_entries_eq, charge_literal_entries_iff]
  all_goals simp [Model.Spending, Model.prefixCost, Model.literalCost, Model.valueCost,
    mixed, vector0, vector1, vector2, vector3]
  all_goals apply UScalar.eq_of_val_eq
  all_goals rfl

/-- The maximum representable allowance still conserves the complete Nat cost. -/
theorem maximum_allowance_has_exact_remainder :
    ∃ remaining, charge_telescope_literal_entries mixed largest = ok (.Ok remaining) ∧
      remaining.val + 6 = Usize.max := by
  have cost : Model.prefixCost mixed.val Model.literalCost mixed.val.length = 6 := by
    simp [Model.prefixCost, Model.literalCost, Model.valueCost, mixed, vector0, vector1, vector2, vector3]
  have enough : Model.prefixCost mixed.val Model.literalCost mixed.val.length ≤ largest.val := by
    rw [cost]
    have maxValue : largest.val = Usize.max := by simp [largest]
    rw [maxValue]
    scalar_tac
  obtain ⟨remaining, actual⟩ := (charge_literal_entries_success_iff mixed largest).mpr enough
  have accounted := (charge_literal_entries_remaining mixed largest remaining actual).1
  refine ⟨remaining, ?_, ?_⟩
  · rw [charge_telescope_literal_entries_eq]
    exact actual
  · rw [cost] at accounted
    have maxValue : largest.val = Usize.max := by simp [largest]
    omega

/-- The actual checked return supplies downstream first-refusal evidence. -/
theorem returned_refusal_supplies_first_failure_evidence :
    ∃ checked, charge_telescope_literal_entries mixed 4#usize = ok checked ∧
      Model.Spending mixed.val Model.literalCost 4#usize mixed.val.length checked ∧
      checked = .Err (.Entries 5#usize 3#usize 2#usize) ∧
      ∀ position, position ≤ 5 → Model.prefixCost mixed.val Model.literalCost position ≤ 4 := by
  obtain ⟨checked, actual, spending⟩ := charge_telescope_literal_entries_total mixed 4#usize
  have expected := mixed_refusal_thresholds_retain_payload.2.2.2.2.1
  have same : checked = .Err (.Entries 5#usize 3#usize 2#usize) := Result.ok.inj (actual.symm.trans expected)
  have helper : quiver_charging.charge_literal_entries mixed 4#usize =
      ok (.Err (.Entries 5#usize 3#usize 2#usize)) := by
    rw [← charge_telescope_literal_entries_eq]
    exact expected
  obtain ⟨_, _, _, _, _, earlier⟩ := charge_literal_entries_first_failure mixed 4#usize 5#usize 3#usize 2#usize helper
  exact ⟨checked, actual, spending, same, earlier⟩

/-- An actual refusal cannot be replaced by a later field, altered remainder or Context. -/
theorem wrong_refusal_payloads_are_rejected :
    charge_telescope_literal_entries mixed 4#usize ≠ ok (.Err (.Entries 6#usize 1#usize 0#usize)) ∧
    charge_telescope_literal_entries mixed 4#usize ≠ ok (.Err (.Entries 5#usize 3#usize 1#usize)) ∧
    charge_telescope_literal_entries mixed 4#usize ≠ ok (.Err .Context) := by
  have actual := mixed_refusal_thresholds_retain_payload.2.2.2.2.1
  rw [actual]
  simp

end Minerva.Verification.VavTelescopeCharging.Controls

/-- info: 'Minerva.Verification.VavTelescopeCharging.Controls.empty_preserves_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCharging.Controls.empty_preserves_allowance

/-- info: 'Minerva.Verification.VavTelescopeCharging.Controls.raw_zero_cost_fields_preserve_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCharging.Controls.raw_zero_cost_fields_preserve_allowance

/-- info: 'Minerva.Verification.VavTelescopeCharging.Controls.repeated_literals_share_one_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCharging.Controls.repeated_literals_share_one_allowance

/-- info: 'Minerva.Verification.VavTelescopeCharging.Controls.mixed_success_retains_exact_remainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCharging.Controls.mixed_success_retains_exact_remainder

/-- info: 'Minerva.Verification.VavTelescopeCharging.Controls.mixed_refusal_thresholds_retain_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCharging.Controls.mixed_refusal_thresholds_retain_payload

/-- info: 'Minerva.Verification.VavTelescopeCharging.Controls.maximum_allowance_has_exact_remainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCharging.Controls.maximum_allowance_has_exact_remainder

/-- info: 'Minerva.Verification.VavTelescopeCharging.Controls.returned_refusal_supplies_first_failure_evidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCharging.Controls.returned_refusal_supplies_first_failure_evidence

/-- info: 'Minerva.Verification.VavTelescopeCharging.Controls.wrong_refusal_payloads_are_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCharging.Controls.wrong_refusal_payloads_are_rejected
