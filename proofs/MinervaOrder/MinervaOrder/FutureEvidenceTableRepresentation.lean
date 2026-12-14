import MinervaOrder.FiniteTable
import MinervaOrder.FutureEvidenceTable

namespace MinervaOrder.FutureEvidence.Algebra

open CategoryTheory RestrictedEvidence

universe u v

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u}
  {θ : D ⟶ E} {B : D.Elements ⥤ Type u} {c : E.Elements}

/-- Independent entries require an exact argument index, not a covering list with duplicates. -/
noncomputable def decodeTable (stable : Cartesian θ) {n : Nat}
    (indices : Fin n ≃ CurrentArgument θ c) {Code : Fin n → Type v}
    (decode : ∀ i, Code i → B.obj ⟨c.1, (indices i).val⟩) (table : ∀ i, Code i) :
    ((valueDependentProduct θ).obj B).obj c :=
  (dependentTableEquiv stable B c).symm
    (Equiv.piCongrLeft (fun x : CurrentArgument θ c => B.obj ⟨c.1, x.val⟩) indices
      (fun i => decode i (table i)))

theorem decodeTable_entry (stable : Cartesian θ) {n : Nat}
    (indices : Fin n ≃ CurrentArgument θ c) {Code : Fin n → Type v}
    (decode : ∀ i, Code i → B.obj ⟨c.1, (indices i).val⟩) (table : ∀ i, Code i) (i : Fin n) :
    dependentTableEquiv stable B c (decodeTable stable indices decode table) (indices i) =
      decode i (table i) := by
  simp [decodeTable]

theorem decodeTable_eq_iff (stable : Cartesian θ) {n : Nat}
    (indices : Fin n ≃ CurrentArgument θ c) {Code : Fin n → Type v}
    (decode : ∀ i, Code i → B.obj ⟨c.1, (indices i).val⟩) (left right : ∀ i, Code i) :
    decodeTable stable indices decode left = decodeTable stable indices decode right ↔
      ∀ i, decode i (left i) = decode i (right i) := by
  constructor
  · intro same i
    simpa only [decodeTable_entry] using
      congrArg (fun f => dependentTableEquiv stable B c f (indices i)) same
  · intro same
    apply (dependentTableEquiv stable B c).injective
    funext x
    obtain ⟨i, rfl⟩ := indices.surjective x
    simpa only [decodeTable_entry] using same i

/-- The verdict is exact at `c`; negative verdicts need not survive future transport. -/
theorem compareTable_eq_true (stable : Cartesian θ) {n : Nat}
    (indices : Fin n ≃ CurrentArgument θ c) {Code : Fin n → Type v}
    (decode : ∀ i, Code i → B.obj ⟨c.1, (indices i).val⟩)
    (equal : ∀ i, Code i → Code i → Bool)
    (reflects : ∀ i a b, equal i a b = true ↔ decode i a = decode i b)
    (left right : ∀ i, Code i) :
    FiniteTable.compare equal left right = true ↔
      decodeTable stable indices decode left = decodeTable stable indices decode right :=
  (FiniteTable.compare_eq_true decode equal reflects left right).trans
    (decodeTable_eq_iff stable indices decode left right).symm

end MinervaOrder.FutureEvidence.Algebra

/-- info: 'MinervaOrder.FutureEvidence.Algebra.decodeTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.decodeTable

/-- info: 'MinervaOrder.FutureEvidence.Algebra.decodeTable_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.decodeTable_entry

/-- info: 'MinervaOrder.FutureEvidence.Algebra.decodeTable_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.decodeTable_eq_iff

/-- info: 'MinervaOrder.FutureEvidence.Algebra.compareTable_eq_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.compareTable_eq_true
