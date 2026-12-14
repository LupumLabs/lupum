import Intuit.Dense.Predicates
import Intuit.Dense.Certificate

/-! Dense row predicates retain lawful witnesses, strict ranks and complete signature numbering. -/

namespace Intuit.Dense.Exclusions

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

abbrev Table {a k : ℕ} (code : Program (Fin a) k) := CertificateCheck.ExclusionTable code

def TargetLaw {a k : ℕ} (code : Program (Fin a) k) (table : Table code)
    (source : Signature a code) (entry : Signature.Exclusion code) (target : Signature a code) : Prop :=
  Signature.Local code target → Signature.Witness code source entry.reason target →
    CertificateCheck.precedes entry table[(StorageNumbering.signatureIndex code target).val] = true

def RowLaw {a k : ℕ} (code : Program (Fin a) k) (table : Table code)
    (source : Signature a code) (entry : Signature.Exclusion code) : Prop :=
  source.2 entry.reason = false ∧ ∀ target, TargetLaw code table source entry target

def SlotLaw {a k : ℕ} (code : Program (Fin a) k) (table : Table code)
    (index : Fin (2 ^ (a + code.impCount))) : Prop :=
  match table[index.val] with
  | none => True
  | some entry => Signature.Local code ((StorageNumbering.signatureIndex code).symm index) →
      RowLaw code table ((StorageNumbering.signatureIndex code).symm index) entry

theorem row_law_iff {a k : ℕ} (code : Program (Fin a) k) (table : Table code)
    (source : Signature a code) (entry : Signature.Exclusion code) :
    (CertificateCheck.checkRow code table source entry).accepted = true ↔ RowLaw code table source entry := by
  rw [CertificateCheck.check_row_iff]
  apply and_congr_right
  intro _
  constructor
  · intro checked target lawful witness
    exact (CertificateCheck.precedes_iff entry _).mpr (checked ⟨target, lawful⟩ witness)
  · intro checked target witness
    exact (CertificateCheck.precedes_iff entry _).mp (checked target.val target.property witness)

theorem slots_iff {a k : ℕ} (code : Program (Fin a) k) (table : Table code) :
    (CertificateCheck.checkExclusions code table).accepted = true ↔ ∀ index, SlotLaw code table index := by
  simp only [CertificateCheck.checkExclusions, CertificateCheck.all_iff]
  apply forall_congr'
  intro index
  by_cases lawful : Signature.Local code ((StorageNumbering.signatureIndex code).symm index)
  · rw [if_pos lawful]
    cases slot : table[index.val] with
    | none => simp only [CertificateCheck.one, SlotLaw, slot]
    | some entry => simpa only [SlotLaw, slot, lawful, true_implies] using row_law_iff code table _ entry
  · rw [if_neg lawful]
    cases slot : table[index.val] <;> simp only [CertificateCheck.one, SlotLaw, slot, lawful, false_implies]

end Intuit.Dense.Exclusions

/-- info: 'Intuit.Dense.Exclusions.row_law_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.row_law_iff

/-- info: 'Intuit.Dense.Exclusions.slots_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.slots_iff
