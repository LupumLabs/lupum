import Intuit.Dense.SaturationState

/-! Selection searches all remaining local witnesses before granting a removal reason. -/

namespace Intuit.Dense.Saturation

open Aeneas Aeneas.Std intuit
open MinervaOrder.Intuitionistic.Finite
open Exclusions

def WitnessAt {layout : dense.DenseLayout} (basis : Basis layout) (storage : Admission.Exclusions)
    (source : Fin layout.signatures.val) (reason : basis.code.Implications)
    (target : Fin layout.signatures.val) : Prop :=
  storage.val.getD target.val none = none ∧
    Signature.Local basis.code (basis.key target) ∧ Signature.Witness basis.code (basis.key source) reason (basis.key target)

def HasWitness {layout : dense.DenseLayout} (basis : Basis layout) (storage : Admission.Exclusions)
    (source : Fin layout.signatures.val) (reason : basis.code.Implications) : Prop :=
  ∃ target, WitnessAt basis storage source reason target

def SelectionLaw {layout : dense.DenseLayout} (basis : Basis layout) (storage : Admission.Exclusions)
    (source : Fin layout.signatures.val) : Option Std.Usize → Prop
  | none => Signature.Local basis.code (basis.key source) → ∀ reason,
      (basis.key source).2 reason = false → HasWitness basis storage source reason
  | some position => Signature.Local basis.code (basis.key source) ∧ ∃ reason,
      position.val = (basis.code.implicationAt reason).position.val ∧
      (basis.key source).2 reason = false ∧ ¬HasWitness basis storage source reason

def StableSlot {layout : dense.DenseLayout} (basis : Basis layout) (storage : Admission.Exclusions)
    (source : Fin layout.signatures.val) : Prop :=
  storage.val.getD source.val none = none → SelectionLaw basis storage source none

theorem blocked_iff {layout : dense.DenseLayout} {basis : Basis layout} {storage : Admission.Exclusions}
    {state : Signature.Serial.State basis.code} (represented : Represents basis storage state)
    (source : Fin layout.signatures.val) (reason : basis.code.Implications) :
    ¬HasWitness basis storage source reason ↔ ∀ target : Signature.LocalType basis.code,
      state.records target = none → ¬Signature.Witness basis.code (basis.key source) reason target.val := by
  constructor
  · intro absent target pending witness
    obtain ⟨i, same⟩ := basis.key_surjective target.val
    have lawful : Signature.Local basis.code (basis.key i) := same.symm ▸ target.property
    have equal : (⟨basis.key i, lawful⟩ : Signature.LocalType basis.code) = target := Subtype.ext same
    apply absent
    refine ⟨i, (absent_iff represented i lawful).mpr ?_, lawful, ?_⟩
    · simpa only [equal] using pending
    · simpa only [same] using witness
  · rintro blocked ⟨target, pending, lawful, witness⟩
    exact blocked ⟨basis.key target, lawful⟩ ((absent_iff represented target lawful).mp pending) witness

theorem selected_removable {layout : dense.DenseLayout} {basis : Basis layout} {storage : Admission.Exclusions}
    {state : Signature.Serial.State basis.code} (represented : Represents basis storage state)
    (source : Fin layout.signatures.val) (position : Std.Usize)
    (pending : storage.val.getD source.val none = none) (selected : SelectionLaw basis storage source (some position)) :
    ∃ lawful reason, position.val = (basis.code.implicationAt reason).position.val ∧
      Signature.Serial.Removable basis.code state.records ⟨basis.key source, lawful⟩ reason := by
  obtain ⟨lawful, reason, coordinate, missing, absent⟩ := selected
  exact ⟨lawful, reason, coordinate, (absent_iff represented source lawful).mp pending, missing,
    (blocked_iff represented source reason).mp absent⟩

theorem stable_settled {layout : dense.DenseLayout} {basis : Basis layout} {storage : Admission.Exclusions}
    {state : Signature.Serial.State basis.code} (represented : Represents basis storage state)
    (stable : ∀ source, StableSlot basis storage source) : Signature.Serial.Settled basis.code state := by
  intro source present reason missing
  have pending := (Signature.Serial.mem_remaining basis.code state.records source).mp present
  obtain ⟨i, same⟩ := basis.key_surjective source.val
  have lawful : Signature.Local basis.code (basis.key i) := same.symm ▸ source.property
  have equal : (⟨basis.key i, lawful⟩ : Signature.LocalType basis.code) = source := Subtype.ext same
  have rawPending := (absent_iff represented i lawful).mpr (by simpa only [equal] using pending)
  obtain ⟨target, available, localRules, witness⟩ := stable i rawPending lawful reason (by simpa only [same] using missing)
  refine ⟨⟨basis.key target, localRules⟩,
    (Signature.Serial.mem_remaining basis.code state.records _).mpr ((absent_iff represented target localRules).mp available), ?_⟩
  simpa only [same] using witness

end Intuit.Dense.Saturation

/-- info: 'Intuit.Dense.Saturation.blocked_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.blocked_iff

/-- info: 'Intuit.Dense.Saturation.selected_removable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.selected_removable

/-- info: 'Intuit.Dense.Saturation.stable_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.stable_settled
