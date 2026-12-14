import MinervaOrder.IntuitionisticSerialCompletion
import MinervaOrder.IntuitionisticCertificateCompleteness

/-! Serial insertion changes exactly one cell in the existing dense certificate numbering. -/

namespace MinervaOrder.Intuitionistic.Finite.Signature.Serial

open CertificateCheck StorageNumbering

variable {a k : ℕ} (code : Program (Fin a) k)

theorem records_set (table : ExclusionTable code) (source : LocalType code) (entry : Exclusion code) :
    records code (table.set (signatureIndex code source.val).val (some entry)) =
      insert code (records code table) source entry := by
  classical
  funext target
  by_cases same : target = source
  · subst target
    simp [records, insert_source]
  · have different : (signatureIndex code source.val).val ≠ (signatureIndex code target.val).val := by
      intro equal
      exact same (Subtype.ext ((signatureIndex code).injective (Fin.ext equal))).symm
    simp [records, different, insert_other, same]

theorem exclusionTable_insert (records : Exclusions code) (source : LocalType code) (entry : Exclusion code) :
    exclusionTable code (insert code records source entry) =
      (exclusionTable code records).set (signatureIndex code source.val).val (some entry) := by
  classical
  apply Vector.ext
  intro i inside
  let key := (signatureIndex code).symm ⟨i, inside⟩
  by_cases same : (signatureIndex code source.val).val = i
  · have keyEq : key = source.val := by
      dsimp [key]
      rw [← show signatureIndex code source.val = ⟨i, inside⟩ from Fin.ext same]
      exact (signatureIndex code).symm_apply_apply source.val
    simp only [exclusionTable, Vector.getElem_ofFn, Vector.getElem_set, same, ↓reduceIte]
    change (if lawful : Local code key then insert code records source entry ⟨key, lawful⟩ else none) = _
    simp [keyEq, source.property, insert_source]
  · simp only [exclusionTable, Vector.getElem_ofFn, Vector.getElem_set, same, ↓reduceIte]
    change (if lawful : Local code key then insert code records source entry ⟨key, lawful⟩ else none) =
      (if lawful : Local code key then records ⟨key, lawful⟩ else none)
    split
    · rename_i lawful
      have different : (⟨key, lawful⟩ : LocalType code) ≠ source := by
        intro equal
        apply same
        have keyEq := congrArg Subtype.val equal
        have indexed := congrArg (signatureIndex code) keyEq
        simpa [key] using (congrArg Fin.val indexed).symm
      exact insert_other code records source _ entry different
    · rfl

theorem remove_table (state : State code) (source : LocalType code) (reason : code.Implications)
    (removable : Removable code state.records source reason) :
    exclusionTable code (remove code state source reason removable).records =
      (exclusionTable code state.records).set (signatureIndex code source.val).val
        (some ⟨reason, ⟨state.count + 1, by omega⟩⟩) :=
  exclusionTable_insert code state.records source _

theorem state_table_checked (state : State code) :
    (checkExclusions code (exclusionTable code state.records)).accepted = true := by
  rw [check_exclusions_iff, records_exclusionTable]
  exact state.valid

theorem state_table_rank (state : State code) (i : Fin (2 ^ (a + code.impCount))) (entry : Exclusion code)
    (found : (exclusionTable code state.records)[i.val] = some entry) :
    entry.rank.val ≤ 2 ^ (a + code.impCount) :=
  exclusionTable_rank code state.records (rank_bound code state) i entry found

theorem nonlocal_slot_empty (state : State code) (i : Fin (2 ^ (a + code.impCount)))
    (invalid : ¬Local code ((signatureIndex code).symm i)) :
    (exclusionTable code state.records)[i.val] = none := by
  simp [exclusionTable, invalid]

end MinervaOrder.Intuitionistic.Finite.Signature.Serial

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.records_set' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.records_set

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.exclusionTable_insert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.exclusionTable_insert

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.remove_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.remove_table

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.state_table_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.state_table_checked

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.state_table_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.state_table_rank

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.nonlocal_slot_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.nonlocal_slot_empty
