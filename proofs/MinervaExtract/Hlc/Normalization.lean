/-
Source-derived HLC normalization at a mint boundary.

A physical reading strictly after the committed clock position resets the
logical component. Fixed station and kairotic fields therefore produce one
full packed stamp independently of the earlier branch history.
-/
import Hlc.Funs

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace Hlc

/-- The next physical reading is strictly after the optional committed state. -/
def BelowReading : Option (Std.U64 × Std.U16) → Std.U64 → Prop
  | none, _ => True
  | some (physical, _), reading => physical.val < reading.val

/-- The full stamp minted from a fresh clock at the selected reading. -/
def normalizedStamp (reading : Std.U64) (station : Std.U32)
    (kairotic : Std.U16) : Result Std.U128 :=
  minerva.kairos.clock.clock_mint_fold_extraction_root
    none reading station kairotic

/-- Saturating subtraction is zero when its left operand does not exceed its right. -/
theorem saturating_sub_eq_zero_of_le (left right : Std.U64)
    (ordered : left.val ≤ right.val) :
    core.num.U64.saturating_sub left right = 0#u64 := by
  apply UScalar.eq_imp
  change (BitVec.ofNat 64 (max 0 (left.val - right.val))).toNat = 0
  rw [show max 0 (left.val - right.val) = 0 by omega]
  rfl

/-- Machine `u64` subtraction from itself returns zero. -/
theorem u64_sub_self (value : Std.U64) :
    value - value = ok 0#u64 := by
  change UScalar.sub value value = ok 0#u64
  unfold UScalar.sub
  simp only [Nat.lt_irrefl, ↓reduceIte, Result.ok.injEq]
  rw [Nat.sub_self]
  rfl

/-- Zero is not the `u16` logical-counter ceiling. -/
theorem u16_zero_ne_max : (0#u16) ≠ core.num.U16.MAX := by decide

/-- The normalized result is the shipped packer at `(reading, 0, station, tag)`. -/
theorem normalizedStamp_eq_packed (reading : Std.U64) (station : Std.U32)
    (kairotic : Std.U16) :
    normalizedStamp reading station kairotic =
      minerva.kairos.stamp.Kairos.new
        minerva.U16.Insts.MinervaKairosStampToU16
        reading 0#u16 station kairotic := by
  simp [normalizedStamp,
    minerva.kairos.clock.clock_mint_fold_extraction_root,
    minerva.kairos.clock.fold.advance, u64_sub_self, u16_zero_ne_max, lift]

/-- A later physical reading erases the prior HLC branch from the minted stamp. -/
theorem mint_eq_normalized (last : Option (Std.U64 × Std.U16))
    (reading : Std.U64) (station : Std.U32) (kairotic : Std.U16)
    (later : BelowReading last reading) :
    minerva.kairos.clock.clock_mint_fold_extraction_root
        last reading station kairotic =
      normalizedStamp reading station kairotic := by
  cases last with
  | none => rfl
  | some last =>
      rcases last with ⟨physical, logical⟩
      simp only [BelowReading] at later
      have notBackward : ¬reading.val < physical.val := by omega
      have distinct : reading ≠ physical := by
        intro equal
        have equalValues := congrArg UScalar.val equal
        omega
      have priorSkew := saturating_sub_eq_zero_of_le physical reading (by omega)
      have finalSkew := saturating_sub_eq_zero_of_le reading reading (by omega)
      simp [normalizedStamp,
        minerva.kairos.clock.clock_mint_fold_extraction_root,
        minerva.kairos.clock.fold.advance, notBackward, distinct,
        priorSkew, finalSkew, u64_sub_self, u16_zero_ne_max, lift]

/-- Any two branches below a common reading mint the same full raw stamp. -/
theorem mint_invariant (left right : Option (Std.U64 × Std.U16))
    (reading : Std.U64) (station : Std.U32) (kairotic : Std.U16)
    (leftBelow : BelowReading left reading)
    (rightBelow : BelowReading right reading) :
    minerva.kairos.clock.clock_mint_fold_extraction_root
        left reading station kairotic =
      minerva.kairos.clock.clock_mint_fold_extraction_root
        right reading station kairotic := by
  rw [mint_eq_normalized left reading station kairotic leftBelow]
  rw [mint_eq_normalized right reading station kairotic rightBelow]

/-- A later reading mints the exact source-packed normalized identity. -/
theorem mint_eq_packed (last : Option (Std.U64 × Std.U16))
    (reading : Std.U64) (station : Std.U32) (kairotic : Std.U16)
    (later : BelowReading last reading) :
    minerva.kairos.clock.clock_mint_fold_extraction_root
        last reading station kairotic =
      minerva.kairos.stamp.Kairos.new
        minerva.U16.Insts.MinervaKairosStampToU16
        reading 0#u16 station kairotic := by
  rw [mint_eq_normalized last reading station kairotic later]
  exact normalizedStamp_eq_packed reading station kairotic

/-! The scalar and mint laws keep their kernel dependency surfaces explicit. -/

/-- info: 'Hlc.saturating_sub_eq_zero_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms saturating_sub_eq_zero_of_le

/-- info: 'Hlc.u64_sub_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms u64_sub_self

/-- info: 'Hlc.u16_zero_ne_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms u16_zero_ne_max

/-- info: 'Hlc.normalizedStamp_eq_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms normalizedStamp_eq_packed

/-- info: 'Hlc.mint_eq_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mint_eq_normalized

/-- info: 'Hlc.mint_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mint_invariant

/-- info: 'Hlc.mint_eq_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mint_eq_packed

end Hlc
