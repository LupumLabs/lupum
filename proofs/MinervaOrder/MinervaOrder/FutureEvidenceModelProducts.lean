import MinervaOrder.CoherentDependentProducts
import MinervaOrder.CoherentFiniteProducts
import MinervaOrder.FutureEvidenceComprehension
import MinervaOrder.FutureEvidenceBeckChevalley
import MinervaOrder.FutureEvidenceProducts

/-!
# Dependent products at the chosen model interface

The right adjoint is the existing full-algebra dependent product. The
Beck–Chevalley isomorphism is the verified canonical mate for the actual
comprehension pullback. This module does not assume general aggregates.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable (C : Type u) [Category.{u} C]

noncomputable def modelDependentProducts :
    CoherentDependentProducts (comprehension C) (computationIndexing C) where
  pi A := Algebra.dependentProduct (FunctorToTypesSlice.totalProjection A)
  adjunction A := Algebra.dependentProductAdjunction (FunctorToTypesSlice.totalProjection A)
  beckChevalleyIso σ A := Algebra.comprehensionBeckChevalleyIso σ A
  beckChevalleyIso_hom _ _ := rfl

/-- Every finite arity, including zero, uses the full coordinatewise action. -/
noncomputable def modelFiniteProducts : CoherentFiniteProducts (computationIndexing C) where
  product := fun {_} _ _ X => Algebra.product X
  projection X i := Algebra.productProjection X i
  isLimit X := Algebra.productIsLimit X
  comparison := fun {_ _} σ {_} _ X => Algebra.productReindex σ X
  comparison_projection := fun {_ _} σ {_} _ X i => Algebra.productReindex_projection σ X i

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.modelDependentProducts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.modelDependentProducts

/-- info: 'MinervaOrder.FutureEvidence.modelFiniteProducts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.modelFiniteProducts
