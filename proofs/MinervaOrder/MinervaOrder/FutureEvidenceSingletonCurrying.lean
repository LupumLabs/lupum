import MinervaOrder.FutureEvidenceTailSubstitution
import MinervaOrder.FutureEvidenceDependentExtensionMaps

/-!
# Ordinary singleton bodies transpose across tail substitution

The singleton square is a pullback. Its product comparison transposes an
ordinary body without requiring an algebra map from that body.
-/

namespace MinervaOrder.FutureEvidence.TailSubstitution

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {M : NegativeTail Ψ} (h : NegativeMap N M)
  {P : Algebra (totalFunctor Θ).Elements}

noncomputable def bodyEquiv :
    Body P ≃ Body ((Algebra.dependentProduct (totalNatTrans h.map)).obj P) :=
  ((Algebra.valueDependentProductAdjunction (onSingleton h)).homEquiv
    ((Functor.const (singletonContext Ψ).Elements).obj PUnit) _).trans
    (Iso.homCongr (Iso.refl _)
      (monad.forget.mapIso ((Algebra.beckChevalleyIso (singleton_isPullback h)).app P).symm))

noncomputable def curryBody (b : Body P) :
    Body ((Algebra.dependentProduct (totalNatTrans h.map)).obj P) := bodyEquiv h b

noncomputable def evaluationBody
    (b : Body ((Algebra.dependentProduct (totalNatTrans h.map)).obj P)) : Body P :=
  mapBody ((Algebra.dependentProductAdjunction (totalNatTrans h.map)).counit.app P)
    (body h b)

theorem bodyEquiv_symm
    (b : Body ((Algebra.dependentProduct (totalNatTrans h.map)).obj P)) :
    (bodyEquiv h).symm b = evaluationBody h b := by
  change ((Algebra.valueDependentProductAdjunction (onSingleton h)).homEquiv _ _).symm
    (𝟙 _ ≫ b ≫ ((Algebra.beckChevalleyIso (singleton_isPullback h)).hom.app P).f) = _
  rw [Category.id_comp, Adjunction.homEquiv_counit]
  have beta := congrArg (fun f => f.f) (Algebra.beckChevalley_counit
    (totalNatTrans h.map) (onSingleton h) (unitLift Ψ) (unitLift Θ) (singleton_lift h) P)
  change Functor.whiskerLeft (CategoryOfElements.map (onSingleton h))
      (((Algebra.beckChevalleyIso (singleton_isPullback h)).hom.app P).f) ≫
        Algebra.dependentProductEvaluation (onSingleton h) ((Algebra.reindex (unitLift Θ)).obj P).A =
      Functor.whiskerLeft (CategoryOfElements.map (unitLift Θ))
        (Algebra.dependentProductEvaluation (totalNatTrans h.map) P.A) at beta
  change Functor.whiskerLeft (CategoryOfElements.map (onSingleton h))
      (b ≫ ((Algebra.beckChevalleyIso (singleton_isPullback h)).hom.app P).f) ≫
        Algebra.dependentProductEvaluation (onSingleton h) ((Algebra.reindex (unitLift Θ)).obj P).A = _
  rw [Functor.whiskerLeft_comp, Category.assoc]
  exact congrArg (fun k => Functor.whiskerLeft (CategoryOfElements.map (onSingleton h)) b ≫ k) beta

theorem evaluationBody_curryBody (b : Body P) : evaluationBody h (curryBody h b) = b := by
  rw [← bodyEquiv_symm]
  exact (bodyEquiv h).symm_apply_apply b

theorem curryBody_evaluationBody
    (b : Body ((Algebra.dependentProduct (totalNatTrans h.map)).obj P)) :
    curryBody h (evaluationBody h b) = b := by
  rw [← bodyEquiv_symm]
  exact (bodyEquiv h).apply_symm_apply b

theorem curryBody_future (b : Body P) (c : (singletonContext Ψ).Elements)
    {d : (singletonContext Θ).Elements}
    (f : c ⟶ (CategoryOfElements.map (onSingleton h)).obj d) :
    (Algebra.dependentFamilyEquiv (totalNatTrans h.map) P.A
      ((CategoryOfElements.map (unitLift Ψ)).obj c) ((curryBody h b).app c PUnit.unit)).app
        (FunctorToTypesFuturePullback.mapArrow (singleton_lift h) f) = b.app d PUnit.unit := by
  rw [Algebra.dependentFamilyEquiv_apply]
  change (Algebra.dependentProductEvaluation (totalNatTrans h.map) P.A).app
      ((CategoryOfElements.map (unitLift Θ)).obj d)
      ((reindex (unitLift Ψ) ((Algebra.dependentProduct (totalNatTrans h.map)).obj P).A).map f
        ((curryBody h b).app c PUnit.unit)) = _
  have natural := congrArg (fun v =>
    (Algebra.dependentProductEvaluation (totalNatTrans h.map) P.A).app
      ((CategoryOfElements.map (unitLift Θ)).obj d) v) ((curryBody h b).naturality_apply f PUnit.unit)
  exact natural.symm.trans
    (congrArg (fun k => k.app d PUnit.unit) (evaluationBody_curryBody h b))

end MinervaOrder.FutureEvidence.TailSubstitution

/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.bodyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.bodyEquiv

/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.curryBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.curryBody

/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.evaluationBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.evaluationBody

/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.bodyEquiv_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.bodyEquiv_symm

/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.evaluationBody_curryBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.evaluationBody_curryBody

/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.curryBody_evaluationBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.curryBody_evaluationBody

/-- info: 'MinervaOrder.FutureEvidence.TailSubstitution.curryBody_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TailSubstitution.curryBody_future
