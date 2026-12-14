import Vav.Funs

/-! Checked machine arithmetic used by the actual finite-code methods.

The equations retain the Rust domain result inside the outer Aeneas result.
They do not replace generated operations with mathematical arithmetic.
-/

open Aeneas Aeneas.Std Result vav_core

namespace Minerva.Verification.VavFinite

theorem checked_add (left right : Usize) (bound : left.val + right.val ≤ Usize.max) :
    ∃ value, finite.checked (Usize.checked_add left right) = ok (.Ok value) ∧
      value.val = left.val + right.val := by
  have spec := Usize.checked_add_bv_spec left right
  cases computed : Usize.checked_add left right with
  | none => simp only [computed] at spec; omega
  | some value =>
      simp only [computed] at spec
      exact ⟨value, rfl, spec.2.1⟩

theorem checked_mul (left right : Usize) (bound : left.val * right.val ≤ Usize.max) :
    ∃ value, finite.checked (Usize.checked_mul left right) = ok (.Ok value) ∧
      value.val = left.val * right.val := by
  have spec := Usize.checked_mul_bv_spec left right
  cases computed : Usize.checked_mul left right with
  | none => simp only [computed] at spec; omega
  | some value =>
      simp only [computed] at spec
      exact ⟨value, rfl, spec.2.1⟩

theorem checked_add_overflow (left right : Usize) (bound : Usize.max < left.val + right.val) :
    finite.checked (Usize.checked_add left right) = ok (.Err finite.Error.Overflow) := by
  have spec := Usize.checked_add_bv_spec left right
  cases computed : Usize.checked_add left right with
  | none => rfl
  | some value => simp only [computed] at spec; omega

theorem checked_mul_overflow (left right : Usize) (bound : Usize.max < left.val * right.val) :
    finite.checked (Usize.checked_mul left right) = ok (.Err finite.Error.Overflow) := by
  have spec := Usize.checked_mul_bv_spec left right
  cases computed : Usize.checked_mul left right with
  | none => rfl
  | some value => simp only [computed] at spec; omega

end Minerva.Verification.VavFinite

/-- info: 'Minerva.Verification.VavFinite.checked_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.checked_add

/-- info: 'Minerva.Verification.VavFinite.checked_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.checked_mul

/-- info: 'Minerva.Verification.VavFinite.checked_add_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.checked_add_overflow

/-- info: 'Minerva.Verification.VavFinite.checked_mul_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.checked_mul_overflow
