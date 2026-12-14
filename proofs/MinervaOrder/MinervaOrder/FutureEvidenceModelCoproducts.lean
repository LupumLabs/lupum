import MinervaOrder.CoherentCoproducts
import MinervaOrder.FutureEvidenceComprehension
import MinervaOrder.FutureEvidenceCoproduct

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable (C : Type u) [Category.{u} C]

/-- Stable finite coproducts and the canonical branch bijections in both fibres,
including zero branches and arbitrary computation domains. -/
noncomputable def modelCoproducts :
    CoherentCoproducts (comprehension C) (computationIndexing C) where
  coproduct := fun {_} _ _ A => FunctorToTypesCoproduct.coproduct A
  inclusion A i := FunctorToTypesCoproduct.inclusion A i
  isColimit A := FunctorToTypesCoproduct.coproductIsColimit A
  comparison := fun {_ _} _ {_} _ _ => Iso.refl _
  comparison_inclusion := by intros; rfl
  branch_substitution := by intros; rfl
  valueBranches A X Y := FunctorToTypesCoproduct.branchHomEquiv A X Y
  valueBranches_apply := by intros; rfl
  computationBranches A X Y := Algebra.coproductHomEquiv A X Y
  computationBranches_apply := by intros; rfl

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.modelCoproducts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.modelCoproducts
