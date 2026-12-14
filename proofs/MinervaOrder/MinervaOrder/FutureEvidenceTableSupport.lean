import MinervaOrder.FutureEvidenceTableRepresentation
import MinervaOrder.FutureEvidencePresentationSupport

namespace MinervaOrder.FutureEvidence

open CategoryTheory RestrictedEvidence

universe u v w z

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u}
  {θ : D ⟶ E} {B : D.Elements ⥤ Type u} {s t : C}

private def currentGenerators (stable : Cartesian θ) {c : E.Elements} {n : Nat}
    (indices : Fin n ≃ CurrentArgument θ c) :
    Generators (CategoryOfElements.map θ) c n where
  point i := StructuredArrow.mk (indices i).arrow
  covers z := by
    obtain ⟨a, mapped, projected⟩ := stable.1 z.hom.val z.right.2 c.2 z.hom.property
    obtain ⟨i, hi⟩ := indices.surjective ⟨a, projected⟩
    refine ⟨i, ⟨StructuredArrow.homMk
      (CategoryOfElements.homMk (F := D) _ _ z.hom.val ?_) ?_⟩⟩
    · change D.map z.hom.val (indices i).val = z.right.2
      rw [hi]
      exact mapped
    · apply Subtype.ext
      exact Category.id_comp _

private theorem current_realized (stable : Cartesian θ) {c : E.Elements} {n : Nat}
    (indices : Fin n ≃ CurrentArgument θ c) {Entry : Fin n → Type z}
    (decode : ∀ i, Entry i → B.obj ⟨c.1, (indices i).val⟩) (code : ∀ i, Entry i)
    (value : ((Algebra.valueDependentProduct θ).obj B).obj c)
    (realized : Algebra.decodeTable stable indices decode code = value) (i : Fin n) :
    decode i (code i) = Algebra.evaluateGenerators (currentGenerators stable indices) value i := by
  have entry := Algebra.decodeTable_entry stable indices decode code i
  rw [realized] at entry
  exact entry.symm

/-- Complete local producers supply candidates; the table comparator supplies exact matching. -/
noncomputable def presentTableSupportPredecessors (stable : Cartesian θ)
    (M : Computation ((Algebra.valueDependentProduct θ).obj B)) (f : s ⟶ t)
    (target : M.supportContext.obj t) {ContextCode : Type v}
    (contexts : FinitePresentation ContextCode {e // E.map f e = target.1})
    {WitnessCode : ContextCode → Type w}
    (producer : ∀ c, FinitePresentation (WitnessCode c)
      (M.support.obj ⟨s, (contexts.decode c).1⟩))
    {n : Nat} (indices : Fin n ≃ CurrentArgument θ ⟨t, target.1⟩)
    {Entry : Fin n → Type z}
    (decode : ∀ i, Entry i → B.obj ⟨t, (indices i).val⟩)
    (equal : ∀ i, Entry i → Entry i → Bool)
    (reflects : ∀ i a b, equal i a b = true ↔ decode i a = decode i b)
    (targetCode : ∀ i, Entry i)
    (targetRealized : Algebra.decodeTable stable indices decode targetCode = target.2.1)
    (transported : (Σ c, WitnessCode c) → ∀ i, Entry i)
    (transportRealized : ∀ code,
      Algebra.decodeTable stable indices decode (transported code) =
        ((Algebra.valueDependentProduct θ).obj B).map
          ((M.presentSupportCandidates f target contexts producer).decode code).arrow
          ((M.presentSupportCandidates f target contexts producer).decode code).2.1) :
    FinitePresentation {code // FiniteTable.compare equal (transported code) targetCode = true}
      {point : M.supportContext.obj s // M.supportContext.map f point = target} :=
  presentFunctionSupportPredecessors M f target contexts producer
    (currentGenerators stable indices) decode equal reflects targetCode
    (current_realized stable indices decode targetCode _ targetRealized) transported
    (fun code => current_realized stable indices decode (transported code) _ (transportRealized code))

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.presentTableSupportPredecessors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.presentTableSupportPredecessors
