import Intuit.Evaluation

/-! Kernel-check of the fixed eight-world D5 frame using the existing Intuit
    finite-model and forcing semantics. This module proves no concrete lifting. -/

set_option maxRecDepth 1024
set_option maxHeartbeats 1000000

namespace Minerva.Verification.Issy.SharedBoundsFrame

open Aeneas Aeneas.Std
open MinervaOrder.Intuitionistic
open MinervaOrder.Intuitionistic.Finite

abbrev World := Fin 8
abbrev IFormula := MinervaOrder.Intuitionistic.Formula (Fin 2)

def Z0 : World := 0
def Z1 : World := 1
def Z2 : World := 2
def L0 : World := 3
def L1 : World := 4
def R0 : World := 5
def R1 : World := 6
def B  : World := 7

theorem world_order : [Z0.val, Z1.val, Z2.val, L0.val, L1.val, R0.val, R1.val, B.val]
    = [0, 1, 2, 3, 4, 5, 6, 7] := rfl

def observerFrame : intuit.frame.Frame :=
  ⟨8#usize, ⟨[
    true,  false, false, false, false, false, false, false,
    true,  true,  false, true,  false, true,  false, false,
    true,  true,  true,  true,  true,  true,  true,  true,
    false, false, false, true,  false, false, false, false,
    false, false, false, true,  true,  false, false, true,
    false, false, false, false, false, true,  false, false,
    false, false, false, false, false, true,  true,  true,
    false, false, false, false, false, false, false, true
  ], by scalar_tac⟩⟩

theorem observerFrame_valid : Intuit.Frame.Valid observerFrame := by
  refine ⟨rfl, ?_⟩
  intro source hs
  have source_cases : source = 0 ∨ source = 1 ∨ source = 2 ∨ source = 3 ∨
      source = 4 ∨ source = 5 ∨ source = 6 ∨ source = 7 := by
    change source < 8 at hs
    omega
  constructor
  · rcases source_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Intuit.Frame.access, observerFrame]
  · intro via hv target ht
    have via_cases : via = 0 ∨ via = 1 ∨ via = 2 ∨ via = 3 ∨
        via = 4 ∨ via = 5 ∨ via = 6 ∨ via = 7 := by
      change via < 8 at hv
      omega
    have target_cases : target = 0 ∨ target = 1 ∨ target = 2 ∨ target = 3 ∨
        target = 4 ∨ target = 5 ∨ target = 6 ∨ target = 7 := by
      change target < 8 at ht
      omega
    rcases source_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases via_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases target_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Intuit.Frame.TransitiveAt, Intuit.Frame.access, observerFrame]

def observerModel : intuit.model.Model :=
  ⟨observerFrame, 2#usize, ⟨[
    false, false, false, false, false, false,
    true,  false,
    true,  false,
    false, true,
    false, true,
    true,  true
  ], by scalar_tac⟩⟩

theorem observerModel_valid : Intuit.Model.Valid observerModel := by
  refine ⟨observerFrame_valid, rfl, ?_⟩
  intro source hs target ht atom ha
  have source_cases : source = 0 ∨ source = 1 ∨ source = 2 ∨ source = 3 ∨
      source = 4 ∨ source = 5 ∨ source = 6 ∨ source = 7 := by
    change source < 8 at hs
    omega
  have target_cases : target = 0 ∨ target = 1 ∨ target = 2 ∨ target = 3 ∨
      target = 4 ∨ target = 5 ∨ target = 6 ∨ target = 7 := by
    change target < 8 at ht
    omega
  have atom_cases : atom = 0 ∨ atom = 1 := by
    change atom < 2 at ha
    omega
  rcases source_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases target_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases atom_cases with rfl | rfl <;>
    simp [Intuit.Model.PersistentAt, Intuit.Frame.access, Intuit.Model.value,
      observerModel, observerFrame]

abbrev finiteFrame := Intuit.Frame.semantic observerFrame observerFrame_valid
abbrev finiteModel := Intuit.Model.semantic observerModel observerModel_valid

/-- The D5 mask is exactly the existing two-atom valuation. -/
def d5P (world : World) : Bool := Intuit.Model.value observerModel world.val 0
def d5Q (world : World) : Bool := Intuit.Model.value observerModel world.val 1

def d5Residual (world : World) : Nat :=
  match world.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | 4 => 1
  | 5 => 0
  | 6 => 1
  | _ => 0

def d5Added (source target : World) : Nat :=
  (if d5P source = false ∧ d5P target = true then 1 else 0) +
  (if d5Q source = false ∧ d5Q target = true then 1 else 0)

def d5Future (source target : World) : Prop :=
  (d5P source = true → d5P target = true) ∧
  (d5Q source = true → d5Q target = true) ∧
  d5Added source target + d5Residual target ≤ d5Residual source

theorem observerFrame_matches_d5 (source target : World) :
    Intuit.Frame.access observerFrame source.val target.val = true ↔
      d5Future source target := by
  have source_cases : source.val = 0 ∨ source.val = 1 ∨ source.val = 2 ∨
      source.val = 3 ∨ source.val = 4 ∨ source.val = 5 ∨
      source.val = 6 ∨ source.val = 7 := by omega
  have target_cases : target.val = 0 ∨ target.val = 1 ∨ target.val = 2 ∨
      target.val = 3 ∨ target.val = 4 ∨ target.val = 5 ∨
      target.val = 6 ∨ target.val = 7 := by omega
  rcases source_cases with hs0 | hs1 | hs2 | hs3 | hs4 | hs5 | hs6 | hs7 <;>
    rcases target_cases with ht0 | ht1 | ht2 | ht3 | ht4 | ht5 | ht6 | ht7 <;>
    simp_all [d5Future, d5Added, d5Residual, d5P, d5Q,
      Intuit.Frame.access, Intuit.Model.value, observerModel, observerFrame]

def rowMask (source : World) : Nat :=
  (if Intuit.Frame.access observerFrame source.val 0 = true then 1 else 0) +
  (if Intuit.Frame.access observerFrame source.val 1 = true then 2 else 0) +
  (if Intuit.Frame.access observerFrame source.val 2 = true then 4 else 0) +
  (if Intuit.Frame.access observerFrame source.val 3 = true then 8 else 0) +
  (if Intuit.Frame.access observerFrame source.val 4 = true then 16 else 0) +
  (if Intuit.Frame.access observerFrame source.val 5 = true then 32 else 0) +
  (if Intuit.Frame.access observerFrame source.val 6 = true then 64 else 0) +
  (if Intuit.Frame.access observerFrame source.val 7 = true then 128 else 0)

theorem observerFrame_row_masks :
    [rowMask Z0, rowMask Z1, rowMask Z2, rowMask L0,
      rowMask L1, rowMask R0, rowMask R1, rowMask B] =
      [0x01, 0x2b, 0xff, 0x08, 0x98, 0x20, 0xe0, 0x80] := by decide

theorem observerFrame_true_cells : observerFrame.access.val.count true = 22 := by decide

def forcesAt (world : World) (formula : IFormula) : Prop :=
  finiteModel.semantic.Forces ⟨world⟩ formula

def P : IFormula := .atom 0
def Q : IFormula := .atom 1
def PImpliesNotQ : IFormula := .imp P (Formula.neg Q)
def POrQ : IFormula := .or P Q
def NotPAndQ : IFormula := Formula.neg (.and P Q)

theorem not_forced_of_false_evaluation (formula : IFormula) (world : World)
    (value_false : finiteModel.evaluate formula world = false) :
    ¬ forcesAt world formula := by
  intro forced
  have value_true := (finiteModel.evaluate_iff_forces formula world).mpr forced
  rw [value_false] at value_true
  contradiction

theorem PImpliesNotQ_forced_Z0 : forcesAt Z0 PImpliesNotQ :=
  (finiteModel.evaluate_iff_forces PImpliesNotQ Z0).mp (by decide)

theorem PImpliesNotQ_forced_Z1 : forcesAt Z1 PImpliesNotQ :=
  (finiteModel.evaluate_iff_forces PImpliesNotQ Z1).mp (by decide)

theorem PImpliesNotQ_not_forced_Z2 : ¬ forcesAt Z2 PImpliesNotQ :=
  not_forced_of_false_evaluation PImpliesNotQ Z2 (by decide)

theorem Z2_future_Z0 : (⟨Z2⟩ : MinervaOrder.Intuitionistic.Finite.World finiteFrame) ≤ ⟨Z0⟩ := by
  change finiteFrame.access Z2 Z0 = true
  decide

theorem PImpliesNotQ_neg_not_forced_Z2 :
    ¬ forcesAt Z2 (Formula.neg PImpliesNotQ) := by
  change ¬ finiteModel.semantic.Forces (⟨Z2⟩ : MinervaOrder.Intuitionistic.Finite.World finiteFrame)
    (Formula.neg PImpliesNotQ)
  rw [MinervaOrder.Intuitionistic.Model.forces_neg_iff]
  intro negation
  exact (negation ⟨Z0⟩ Z2_future_Z0) PImpliesNotQ_forced_Z0

theorem Z0_identity_depleted :
    d5P Z0 = false ∧ d5Q Z0 = false ∧ d5Residual Z0 = 0 := by decide

theorem POrQ_not_forced_Z1 : ¬ forcesAt Z1 POrQ :=
  not_forced_of_false_evaluation POrQ Z1 (by decide)

theorem NotPAndQ_forced_Z1 : forcesAt Z1 NotPAndQ :=
  (finiteModel.evaluate_iff_forces NotPAndQ Z1).mp (by decide)

end Minerva.Verification.Issy.SharedBoundsFrame

/-- info: 'Minerva.Verification.Issy.SharedBoundsFrame.world_order' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFrame.world_order

/-- info: 'Minerva.Verification.Issy.SharedBoundsFrame.observerFrame_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFrame.observerFrame_valid

/-- info: 'Minerva.Verification.Issy.SharedBoundsFrame.observerModel_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFrame.observerModel_valid

/-- info: 'Minerva.Verification.Issy.SharedBoundsFrame.observerFrame_matches_d5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFrame.observerFrame_matches_d5

/-- info: 'Minerva.Verification.Issy.SharedBoundsFrame.observerFrame_row_masks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFrame.observerFrame_row_masks

/-- info: 'Minerva.Verification.Issy.SharedBoundsFrame.observerFrame_true_cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFrame.observerFrame_true_cells

/-- info: 'Minerva.Verification.Issy.SharedBoundsFrame.not_forced_of_false_evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFrame.not_forced_of_false_evaluation

/-- info: 'Minerva.Verification.Issy.SharedBoundsFrame.PImpliesNotQ_forced_Z0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFrame.PImpliesNotQ_forced_Z0

/-- info: 'Minerva.Verification.Issy.SharedBoundsFrame.PImpliesNotQ_forced_Z1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFrame.PImpliesNotQ_forced_Z1


/-- info: 'Minerva.Verification.Issy.SharedBoundsFrame.PImpliesNotQ_not_forced_Z2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFrame.PImpliesNotQ_not_forced_Z2

/-- info: 'Minerva.Verification.Issy.SharedBoundsFrame.Z2_future_Z0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFrame.Z2_future_Z0

/-- info: 'Minerva.Verification.Issy.SharedBoundsFrame.PImpliesNotQ_neg_not_forced_Z2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFrame.PImpliesNotQ_neg_not_forced_Z2

/-- info: 'Minerva.Verification.Issy.SharedBoundsFrame.Z0_identity_depleted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFrame.Z0_identity_depleted

/-- info: 'Minerva.Verification.Issy.SharedBoundsFrame.POrQ_not_forced_Z1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFrame.POrQ_not_forced_Z1

/-- info: 'Minerva.Verification.Issy.SharedBoundsFrame.NotPAndQ_forced_Z1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFrame.NotPAndQ_forced_Z1
