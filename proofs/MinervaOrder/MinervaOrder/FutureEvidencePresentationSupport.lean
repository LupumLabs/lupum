import MinervaOrder.FutureEvidencePresentationRepresentation
import MinervaOrder.RestrictedEvidencePresentation

namespace MinervaOrder.FutureEvidence

open CategoryTheory RestrictedEvidence

universe u v w z

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u}
  {θ : D ⟶ E} {B : D.Elements ⥤ Type u} {s t : C}

/-- Future generator answers compare actual target functions; candidate occurrences stay ordered. -/
noncomputable def presentFunctionSupportPredecessors
    (M : Computation ((Algebra.valueDependentProduct θ).obj B)) (f : s ⟶ t)
    (target : M.supportContext.obj t) {ContextCode : Type v}
    (contexts : FinitePresentation ContextCode {e // E.map f e = target.1})
    {WitnessCode : ContextCode → Type w}
    (producer : ∀ c, FinitePresentation (WitnessCode c)
      (M.support.obj ⟨s, (contexts.decode c).1⟩))
    {n : Nat} (G : Generators (CategoryOfElements.map θ) ⟨t, target.1⟩ n)
    {Entry : Fin n → Type z} (decode : ∀ i, Entry i → B.obj (G.point i).right)
    (equal : ∀ i, Entry i → Entry i → Bool)
    (reflects : ∀ i a b, equal i a b = true ↔ decode i a = decode i b)
    (targetCode : ∀ i, Entry i)
    (targetRealized : ∀ i, decode i (targetCode i) = Algebra.evaluateGenerators G target.2.1 i)
    (transported : (Σ c, WitnessCode c) → ∀ i, Entry i)
    (transportRealized : ∀ code i, decode i (transported code i) =
      Algebra.evaluateGenerators G (((Algebra.valueDependentProduct θ).obj B).map
        ((M.presentSupportCandidates f target contexts producer).decode code).arrow
        ((M.presentSupportCandidates f target contexts producer).decode code).2.1) i) :
    FinitePresentation {code // FiniteTable.compare equal (transported code) targetCode = true}
      {point : M.supportContext.obj s // M.supportContext.map f point = target} :=
  M.presentSupportPredecessors f target contexts producer
    (fun code => FiniteTable.compare equal (transported code) targetCode) (by
      intro code
      rw [Algebra.compareGenerators_eq_true G decode equal reflects _ _ _ _
        (transportRealized code) targetRealized]
      exact ((M.presentSupportCandidates f target contexts producer).decode code).matches_iff.symm)

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.presentFunctionSupportPredecessors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.presentFunctionSupportPredecessors
