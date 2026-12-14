import Minerva.Verification.Helly.Checker

set_option warningAsError true

/-! Equality of fixed-size commitment arrays uses the existing slice model. -/

namespace Minerva.Verification.Helly
open Aeneas Aeneas.Std Result WP

variable {α : Type} [DecidableEq α]

local instance {n : Std.Usize} : DecidableEq (Std.Array α n) := by
  unfold Std.Array
  infer_instance

/-- Element laws establish total equality for the actual array primitive model. -/
theorem array_eq (implementation : core.cmp.Eq α) (laws : EqualityLaws implementation)
    {n : Std.Usize} (a b : Std.Array α n) :
    core.array.equality.PartialEqArray.eq implementation.partialEqInst a b =
      ok (decide (a = b)) := by
  have hNe : ∀ x y, implementation.partialEqInst.ne x y ⦃ r => r ↔ ¬ (x = y) ⦄ := by
    intro x y
    rw [laws.ne]
    simp
  obtain ⟨r, hrun, hr⟩ := spec_imp_exists
    (core.slice.cmp.PartialEqSlice.eq_homo_spec implementation.partialEqInst
      a.to_slice b.to_slice hNe)
  have hsame : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]
    constructor
    · exact fun h => Subtype.ext h
    · intro h
      cases h
      rfl
  have hprimitive : core.array.equality.PartialEqArray.eq implementation.partialEqInst a b =
      core.slice.cmp.PartialEqSlice.eq implementation.partialEqInst a.to_slice b.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  rw [hprimitive, hrun]
  have hr' : r = true ↔ a = b := hr.trans hsame
  cases r <;> simp_all

/-- Inequality is the Boolean complement of the proved array equality. -/
theorem array_ne (implementation : core.cmp.Eq α) (laws : EqualityLaws implementation)
    {n : Std.Usize} (a b : Std.Array α n) :
    core.array.equality.PartialEqArray.ne implementation.partialEqInst a b =
      ok (decide (a ≠ b)) := by
  simp [core.array.equality.PartialEqArray.ne, array_eq implementation laws]

private theorem u8_equality_laws : EqualityLaws core.cmp.EqU8 := by
  constructor <;> intros <;> rfl

/-- Commitment bytes require no caller-supplied element equality assumption. -/
theorem byte_array_ne {n : Std.Usize} (a b : Std.Array Std.U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b =
      ok (decide (a ≠ b)) :=
  array_ne core.cmp.EqU8 u8_equality_laws a b

end Minerva.Verification.Helly

/-- info: 'Minerva.Verification.Helly.array_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.array_eq
/-- info: 'Minerva.Verification.Helly.array_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.array_ne

/-- info: 'Minerva.Verification.Helly.byte_array_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.byte_array_ne
