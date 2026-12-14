import MinervaOrder.FutureEvidenceBranches
import MinervaOrder.FunctorToTypesCoproduct

/-!
# Full-algebra branch gluing at every small arity

Both source and target are arbitrary full algebras over the tagged context.
The empty arity is included: the branch datum is an empty dependent function,
and the equivalence gives the unique full algebra map.
-/

namespace MinervaOrder.FutureEvidence.Algebra

open CategoryTheory FunctorToTypesSlice FunctorToTypesCoproduct

universe u

variable {C : Type u} [Category.{u} C] {I : Type u} {Γ : C ⥤ Type u}
  (A : I → Γ.Elements ⥤ Type u)

noncomputable def coproductGlue {X Y : Algebra (totalFunctor (coproduct A)).Elements}
    (f : ∀ i, (reindex (branch A i)).obj X ⟶ (reindex (branch A i)).obj Y) : X ⟶ Y where
  f := FunctorToTypesCoproduct.glue A (fun i => (f i).f)
  h := by
    ext c R
    rcases c with ⟨w, γ, i, a⟩
    exact (action_of_branch (branch A i) (f i)
      (FunctorToTypesCoproduct.glue A (fun j => (f j).f)) rfl ⟨w, γ, a⟩ R).symm

noncomputable def coproductHomEquiv (X Y : Algebra (totalFunctor (coproduct A)).Elements) :
    (X ⟶ Y) ≃ (∀ i, (reindex (branch A i)).obj X ⟶ (reindex (branch A i)).obj Y) where
  toFun f i := (reindex (branch A i)).map f
  invFun := coproductGlue A
  left_inv f := by
    apply Monad.Algebra.Hom.ext
    exact (FunctorToTypesCoproduct.branchHomEquiv A X.A Y.A).symm_apply_apply f.f
  right_inv _ := rfl

theorem coproductGlue_branch {X Y : Algebra (totalFunctor (coproduct A)).Elements}
    (f : ∀ i, (reindex (branch A i)).obj X ⟶ (reindex (branch A i)).obj Y) (i : I) :
    (reindex (branch A i)).map (coproductGlue A f) = f i := rfl

end MinervaOrder.FutureEvidence.Algebra

/-- info: 'MinervaOrder.FutureEvidence.Algebra.coproductGlue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.coproductGlue

/-- info: 'MinervaOrder.FutureEvidence.Algebra.coproductHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.coproductHomEquiv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.coproductGlue_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.coproductGlue_branch
