import Intuit.Dense.Serial

/-! Mutable storage represents one serial state throughout initialization and insertion. -/

namespace Intuit.Dense.Saturation

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite
open Exclusions

def TableFrame (before after : Admission.Exclusions) (stop : ℕ) : Prop :=
  after.val.length = before.val.length ∧ ∀ i, stop ≤ i →
    after.val.getD i none = before.val.getD i none

theorem table_frame_refl (storage : Admission.Exclusions) (stop : ℕ) : TableFrame storage storage stop :=
  ⟨rfl, fun _ _ => rfl⟩

theorem table_frame_trans {before middle after : Admission.Exclusions} {stop : ℕ}
    (first : TableFrame before middle stop) (second : TableFrame middle after stop) :
    TableFrame before after stop :=
  ⟨second.1.trans first.1, fun i inside => (second.2 i inside).trans (first.2 i inside)⟩

theorem table_frame_mono {before after : Admission.Exclusions} {start stop : ℕ}
    (preserved : TableFrame before after start) (bound : start ≤ stop) : TableFrame before after stop :=
  ⟨preserved.1, fun i outside => preserved.2 i (bound.trans outside)⟩

theorem table_value_update (storage : Admission.Exclusions) (index queried : ℕ)
    (value : Option dense.certificate.DenseExclusion) (inside : index < storage.val.length) :
    (storage.setAtNat index value).val.getD queried none =
      if index = queried then value else storage.val.getD queried none := by
  simp only [Slice.setAtNat, List.getD, List.getElem?_set, inside, ite_true]
  split <;> simp_all

theorem table_frame_update {before current : Admission.Exclusions} {stop index : ℕ}
    (value : Option dense.certificate.DenseExclusion) (preserved : TableFrame before current stop)
    (active : index < stop) (inside : index < current.val.length) :
    TableFrame before (current.setAtNat index value) stop := by
  refine ⟨by simpa only [Slice.setAtNat, List.length_set] using preserved.1, ?_⟩
  intro queried outside
  rw [table_value_update current index queried value inside, if_neg (by omega)]
  exact preserved.2 queried outside

structure Represents {layout : dense.DenseLayout} (basis : Basis layout)
    (storage : Admission.Exclusions) (state : Signature.Serial.State basis.code) : Prop where
  capacity : layout.signatures.val ≤ storage.val.length
  slots : ∀ i : Fin layout.signatures.val,
    Admission.ExclusionRepresents layout.subject basis.checked (storage.val.getD i.val none)
      (CertificateCheck.exclusionTable basis.code state.records)[(basis.index i).val]

theorem initial_represents {layout : dense.DenseLayout} (basis : Basis layout)
    (storage : Admission.Exclusions) (capacity : layout.signatures.val ≤ storage.val.length)
    (empty : ∀ i < layout.signatures.val, storage.val.getD i none = none) :
    Represents basis storage (Signature.Serial.initial basis.code) := by
  classical
  refine ⟨capacity, ?_⟩
  intro i
  rw [empty i.val i.isLt]
  simp [CertificateCheck.exclusionTable, Signature.Serial.initial, Admission.ExclusionRepresents]

theorem absent_iff {layout : dense.DenseLayout} {basis : Basis layout} {storage : Admission.Exclusions}
    {state : Signature.Serial.State basis.code} (represented : Represents basis storage state)
    (i : Fin layout.signatures.val) (lawful : Signature.Local basis.code (basis.key i)) :
    storage.val.getD i.val none = none ↔ state.records ⟨basis.key i, lawful⟩ = none := by
  classical
  have checked := represented.slots i
  simp only [CertificateCheck.exclusionTable, Vector.getElem_ofFn] at checked
  change Admission.ExclusionRepresents layout.subject basis.checked (storage.val.getD i.val none)
    (if localRules : Signature.Local basis.code (basis.key i) then state.records ⟨basis.key i, localRules⟩ else none) at checked
  rw [dif_pos lawful] at checked
  cases found : state.records ⟨basis.key i, lawful⟩ with
  | none =>
    simp only [found, Admission.ExclusionRepresents] at checked
    exact ⟨fun _ => rfl, fun _ => checked⟩
  | some entry =>
    simp only [found, Admission.ExclusionRepresents] at checked
    obtain ⟨raw, same, _, _⟩ := checked
    constructor
    · intro absent
      rw [same] at absent
      cases absent
    · intro impossible
      cases impossible

theorem inserted_represents {layout : dense.DenseLayout} (basis : Basis layout)
    (storage : Admission.Exclusions) (state : Signature.Serial.State basis.code)
    (represented : Represents basis storage state) (i : Fin layout.signatures.val)
    (lawful : Signature.Local basis.code (basis.key i)) (reason : basis.code.Implications)
    (removable : Signature.Serial.Removable basis.code state.records ⟨basis.key i, lawful⟩ reason)
    (raw : dense.certificate.DenseExclusion) (rank : raw.rank.val = state.count + 1)
    (position : raw.implication.val = (basis.code.implicationAt reason).position.val) :
    Represents basis (storage.setAtNat i.val (some raw))
      (Signature.Serial.remove basis.code state ⟨basis.key i, lawful⟩ reason removable) := by
  classical
  refine ⟨by simpa only [Slice.setAtNat, List.length_set] using represented.capacity, ?_⟩
  intro j
  rw [Signature.Serial.remove_table, Vector.getElem_set]
  have sourceIndex : (StorageNumbering.signatureIndex basis.code (basis.key i)).val = i.val := by
    simp [Basis.key, Basis.index]
  rw [sourceIndex, table_value_update storage i.val j.val (some raw) (lt_of_lt_of_le i.isLt represented.capacity)]
  change Admission.ExclusionRepresents layout.subject basis.checked
    (if i.val = j.val then some raw else storage.val.getD j.val none)
    (if i.val = j.val then some ⟨reason, ⟨state.count + 1, by omega⟩⟩ else
      (CertificateCheck.exclusionTable basis.code state.records)[(basis.index j).val])
  split
  · exact ⟨raw, rfl, rank.symm, position.symm⟩
  · exact represented.slots j

end Intuit.Dense.Saturation

/-- info: 'Intuit.Dense.Saturation.table_frame_refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.table_frame_refl

/-- info: 'Intuit.Dense.Saturation.table_frame_trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.table_frame_trans

/-- info: 'Intuit.Dense.Saturation.table_frame_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.table_frame_mono

/-- info: 'Intuit.Dense.Saturation.table_value_update' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.table_value_update

/-- info: 'Intuit.Dense.Saturation.table_frame_update' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.table_frame_update

/-- info: 'Intuit.Dense.Saturation.initial_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.initial_represents

/-- info: 'Intuit.Dense.Saturation.absent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.absent_iff

/-- info: 'Intuit.Dense.Saturation.inserted_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.inserted_represents
