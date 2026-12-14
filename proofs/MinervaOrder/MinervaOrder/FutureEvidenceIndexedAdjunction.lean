import MinervaOrder.CoherentIndexedCategory
import MinervaOrder.FutureEvidenceAlgebra

/-!
# The coherent indexed free/forgetful adjunction

Values and full computations are instantiated together over all ordinary
natural context substitutions. The indexed adjunction uses the existing
complete-profile comparisons, including their identity/composition laws.
This supplies the indexing and adjunction component of the model contract;
comprehension and type-former fields are packaged separately.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice

universe u

variable (C : Type u) [Category.{u} C]

abbrev valueIndexing : CoherentIndexedCategory (C ⥤ Type u) where
  Fiber Γ := Γ.Elements ⥤ Type u
  reindex := elementsPrecomp
  identity _ := Iso.refl _
  composition _ _ := Iso.refl _
  identity_left _ _ := by ext; rfl
  identity_right _ _ := by ext; rfl
  associativity _ _ _ _ := by ext; rfl

noncomputable abbrev computationIndexing : CoherentIndexedCategory (C ⥤ Type u) where
  Fiber Γ := Algebra Γ.Elements
  reindex := Algebra.reindex
  identity _ := Algebra.reindexIdentity
  composition σ τ := Algebra.reindexComposition σ τ
  identity_left := Algebra.reindex_identity_left
  identity_right := Algebra.reindex_identity_right
  associativity σ τ υ A := Algebra.reindex_associativity σ τ υ A

noncomputable def indexedFree :
    CoherentIndexedFunctor (valueIndexing C) (computationIndexing C) where
  app Γ := (monad (C := Γ.Elements)).free
  comparison σ := Algebra.freeReindex σ
  identity Γ A := by
    change (Algebra.freeReindex (𝟙 Γ)).hom.app A ≫ monad.free.map (𝟙 A) = _
    rw [CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).trans (Algebra.freeReindex_identity A)
  composition σ τ A := by
    change (Algebra.freeReindex (σ ≫ τ)).hom.app A ≫ monad.free.map (𝟙 _) = _
    rw [CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).trans (Algebra.freeReindex_composition σ τ A)

noncomputable def indexedForget :
    CoherentIndexedFunctor (computationIndexing C) (valueIndexing C) where
  app Γ := (monad (C := Γ.Elements)).forget
  comparison _ := Iso.refl _
  identity _ _ := by ext; rfl
  composition _ _ _ := by ext; rfl

/-- The ordinary free/forgetful adjunction as one coherent indexed object. -/
noncomputable def indexedAdjunction :
    CoherentIndexedAdjunction (valueIndexing C) (computationIndexing C) where
  left := indexedFree C
  right := indexedForget C
  adjunction Γ := (monad (C := Γ.Elements)).adj
  transpose_reindex σ A X f := by
    change Algebra.homEquiv _ _ ((Algebra.freeReindex σ).inv.app A ≫
        (Algebra.reindex σ).map f) = _ ≫ 𝟙 _
    rw [Category.comp_id]
    exact Algebra.homEquiv_reindex σ A X f

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.valueIndexing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.valueIndexing

/-- info: 'MinervaOrder.FutureEvidence.computationIndexing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.computationIndexing

/-- info: 'MinervaOrder.FutureEvidence.indexedFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.indexedFree

/-- info: 'MinervaOrder.FutureEvidence.indexedForget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.indexedForget

/-- info: 'MinervaOrder.FutureEvidence.indexedAdjunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.indexedAdjunction
