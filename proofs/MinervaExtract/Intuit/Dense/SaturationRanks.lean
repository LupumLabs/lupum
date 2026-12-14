import Intuit.Dense.SaturationReceipt

/-! Present raw records occupy exactly the positive ranks up to the removal count. -/

namespace Intuit.Dense.Saturation

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite
open Exclusions

theorem present_record {layout : dense.DenseLayout} (basis : Basis layout)
    (storage : Admission.Exclusions) (state : Signature.Serial.State basis.code)
    (represented : Represents basis storage state) (i : Fin layout.signatures.val)
    (raw : dense.certificate.DenseExclusion) (present : storage.val.getD i.val none = some raw) :
    ∃ lawful : Signature.Local basis.code (basis.key i), ∃ entry,
      state.records ⟨basis.key i, lawful⟩ = some entry ∧ entry.rank.val = raw.rank.val := by
  classical
  have slot := represented.slots i
  simp only [CertificateCheck.exclusionTable, Vector.getElem_ofFn] at slot
  change Admission.ExclusionRepresents layout.subject basis.checked (storage.val.getD i.val none)
    (if lawful : Signature.Local basis.code (basis.key i) then state.records ⟨basis.key i, lawful⟩ else none) at slot
  by_cases lawful : Signature.Local basis.code (basis.key i)
  · rw [dif_pos lawful, present] at slot
    cases recorded : state.records ⟨basis.key i, lawful⟩ with
    | none => simp only [recorded, Admission.ExclusionRepresents] at slot; cases slot
    | some entry =>
      rw [recorded] at slot
      obtain ⟨other, same, rank, _⟩ := slot
      cases same
      exact ⟨lawful, entry, recorded, rank⟩
  · simp only [dif_neg lawful, Admission.ExclusionRepresents, present] at slot
    cases slot

theorem record_present {layout : dense.DenseLayout} (basis : Basis layout)
    (storage : Admission.Exclusions) (state : Signature.Serial.State basis.code)
    (represented : Represents basis storage state) (source : Signature.LocalType basis.code)
    (entry : Signature.Exclusion basis.code) (present : state.records source = some entry) :
    ∃ i : Fin layout.signatures.val, ∃ raw, storage.val.getD i.val none = some raw ∧ raw.rank.val = entry.rank.val := by
  classical
  obtain ⟨i, same⟩ := basis.key_surjective source.val
  have lawful : Signature.Local basis.code (basis.key i) := same ▸ source.property
  have sourceSame : (⟨basis.key i, lawful⟩ : Signature.LocalType basis.code) = source := Subtype.ext same
  have slot := represented.slots i
  simp only [CertificateCheck.exclusionTable, Vector.getElem_ofFn] at slot
  change Admission.ExclusionRepresents layout.subject basis.checked (storage.val.getD i.val none)
    (if localRules : Signature.Local basis.code (basis.key i) then state.records ⟨basis.key i, localRules⟩ else none) at slot
  rw [dif_pos lawful, sourceSame, present] at slot
  obtain ⟨raw, stored, rank, _⟩ := slot
  exact ⟨i, raw, stored, rank.symm⟩

theorem receipt_rank_bound {layout : dense.DenseLayout} (basis : Basis layout)
    (receipt : dense.saturation.DenseSaturation) (meaning : ReceiptMeaning basis receipt)
    (i : Fin layout.signatures.val) (raw : dense.certificate.DenseExclusion)
    (present : receipt.exclusions.val.getD i.val none = some raw) :
    0 < raw.rank.val ∧ raw.rank.val ≤ receipt.removed.val := by
  obtain ⟨state, represented, counted, _, _⟩ := receipt_state basis receipt meaning
  obtain ⟨lawful, entry, recorded, rank⟩ := present_record basis receipt.exclusions state represented i raw present
  exact ⟨rank ▸ entry.rank.property, by rw [←rank, ←counted]; exact state.ranks _ _ recorded⟩

theorem receipt_rank_unique {layout : dense.DenseLayout} (basis : Basis layout)
    (receipt : dense.saturation.DenseSaturation) (meaning : ReceiptMeaning basis receipt)
    (i j : Fin layout.signatures.val) (left right : dense.certificate.DenseExclusion)
    (leftPresent : receipt.exclusions.val.getD i.val none = some left)
    (rightPresent : receipt.exclusions.val.getD j.val none = some right) (same : left.rank = right.rank) : i = j := by
  obtain ⟨state, represented, _, _, ranked⟩ := receipt_state basis receipt meaning
  obtain ⟨leftLocal, leftEntry, leftRecorded, leftRank⟩ :=
    present_record basis receipt.exclusions state represented i left leftPresent
  obtain ⟨rightLocal, rightEntry, rightRecorded, rightRank⟩ :=
    present_record basis receipt.exclusions state represented j right rightPresent
  have equalRanks : leftEntry.rank = rightEntry.rank :=
    Subtype.ext (leftRank.trans ((congrArg (fun rank : Std.Usize => rank.val) same).trans rightRank.symm))
  have equalSources := ranked.unique _ _ _ _ leftRecorded rightRecorded equalRanks
  have equalKeys : basis.key i = basis.key j := congrArg Subtype.val equalSources
  have equalIndices := (StorageNumbering.signatureIndex basis.code).symm.injective equalKeys
  have equalValues : (basis.index i).val = (basis.index j).val := congrArg (fun index => index.val) equalIndices
  exact Fin.ext equalValues

theorem receipt_rank_complete {layout : dense.DenseLayout} (basis : Basis layout)
    (receipt : dense.saturation.DenseSaturation) (meaning : ReceiptMeaning basis receipt)
    (rank : ℕ) (positive : 0 < rank) (bounded : rank ≤ receipt.removed.val) :
    ∃ i : Fin layout.signatures.val, ∃ raw,
      receipt.exclusions.val.getD i.val none = some raw ∧ raw.rank.val = rank := by
  obtain ⟨state, represented, counted, _, ranked⟩ := receipt_state basis receipt meaning
  obtain ⟨source, entry, present, same⟩ := ranked.complete rank positive (counted ▸ bounded)
  obtain ⟨i, raw, stored, rawRank⟩ := record_present basis receipt.exclusions state represented source entry present
  exact ⟨i, raw, stored, rawRank.trans same⟩

theorem receipt_removed_bound {layout : dense.DenseLayout} (basis : Basis layout)
    (receipt : dense.saturation.DenseSaturation) (meaning : ReceiptMeaning basis receipt) :
    receipt.removed.val ≤ layout.signatures.val := by
  obtain ⟨state, _, counted, _, _⟩ := receipt_state basis receipt meaning
  rw [←counted, basis.count]
  exact (Signature.Serial.count_bound basis.code state).trans (Signature.local_card_bound basis.code)

end Intuit.Dense.Saturation

/-- info: 'Intuit.Dense.Saturation.present_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.present_record

/-- info: 'Intuit.Dense.Saturation.record_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.record_present

/-- info: 'Intuit.Dense.Saturation.receipt_rank_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.receipt_rank_bound

/-- info: 'Intuit.Dense.Saturation.receipt_rank_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.receipt_rank_unique

/-- info: 'Intuit.Dense.Saturation.receipt_rank_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.receipt_rank_complete

/-- info: 'Intuit.Dense.Saturation.receipt_removed_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.receipt_removed_bound
