import MinervaOrder.FutureEvidenceAlgebraicBase

/-!
# Ordinary base change and admitted tail substitution

The interchange compares full algebra motives, retaining the chosen restrictions.
-/

namespace MinervaOrder.FutureEvidence.BaseSubstitution

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u} (θ : D ⟶ E)
  {A : E.Elements ⥤ Type u} {Θ Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {M : NegativeTail Ψ} (h : NegativeMap N M)

theorem pullBase_map {P Q : Algebra (totalFunctor Θ).Elements}
    {F : PositiveFamily N P} {G : PositiveFamily N Q} (k : PositiveMap F G)
    (t : Section P.A) :
    AlgebraicSection.pullBase θ (t ≫ k.map.f) =
      AlgebraicSection.pullBase θ t ≫ (positiveMap θ k).map.f := rfl

theorem lift_tail :
    totalNatTrans (negativeMap θ h).map ≫ lift θ Ψ =
      lift θ Θ ≫ Functor.whiskerLeft (CategoryOfElements.map θ) (totalNatTrans h.map) := rfl

noncomputable def motiveTail :
    Algebra.reindex (totalNatTrans h.map) ⋙ motive θ Θ ≅
      motive θ Ψ ⋙ Algebra.reindex (totalNatTrans (negativeMap θ h).map) :=
  (Algebra.liftReindexSquare θ (lift θ Ψ) (lift θ Θ)
    (totalNatTrans (negativeMap θ h).map) (totalNatTrans h.map) (lift_tail θ h)).symm

theorem motiveTail_hom (P : Algebra (totalFunctor Ψ).Elements) :
    ((motiveTail θ h).hom.app P).f =
      𝟙 (((Algebra.reindex (totalNatTrans h.map) ⋙ motive θ Θ).obj P).A) := rfl

private theorem family_cast_heq {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (same : X = Y) (x : K) (v : X.obj x) : (eqToHom same).app x v ≍ v := by
  subst same
  rfl

noncomputable def positiveTail {P : Algebra (totalFunctor Ψ).Elements}
    (F : PositiveFamily M P) :
    PositiveMap (positiveFamily θ (h.positiveFamily F))
      ((negativeMap θ h).positiveFamily (positiveFamily θ F)) where
  map := (motiveTail θ h).hom.app P
  preserves := by
    apply Monad.Algebra.Hom.ext
    ext x v
    change ((negativeMap θ h).positiveTransport (positiveTransport θ F.transport)).f.app x v =
      (positiveTransport θ (h.positiveTransport F.transport)).f.app x v
    rw [NegativeMap.positiveTransport_apply, positiveTransport_apply,
      positiveTransport_apply, NegativeMap.positiveTransport_apply]
    congr 1
    apply eq_of_heq
    exact (family_cast_heq
      (congrArg (fun f => reindex f ((motive θ Ψ).obj P).A)
        (negativeMap θ h).smaller_square.symm) x v).trans
      (family_cast_heq (congrArg (fun f => reindex f P.A) h.smaller_square.symm)
        ((elementsLift (CategoryOfElements.map θ) (liftPair θ Θ)).obj x) v).symm

theorem pullBase_tail {P : Algebra (totalFunctor Ψ).Elements} (t : Section P.A) :
    AlgebraicSection.pullBase θ (AlgebraicSection.pullTail h t) ≫
        ((motiveTail θ h).hom.app P).f =
      AlgebraicSection.pullTail (negativeMap θ h) (AlgebraicSection.pullBase θ t) := by
  ext x v
  rfl

theorem body_tail {P : Algebra (totalFunctor Ψ).Elements} (F : PositiveFamily M P)
    (b : Body P) :
    mapBody ((motiveTail θ h).hom.app P) (body θ (TailSubstitution.body h b)) =
      TailSubstitution.body (negativeMap θ h) (body θ b) := by
  have square := congrArg AlgebraicSection.restrict (pullBase_tail θ h (extend F b))
  rw [AlgebraicSection.restrict_comp,
    AlgebraicSection.restrict_pullBase θ (h.positiveFamily F)
      (AlgebraicSection.algebraic_pullTail h F (AlgebraicSection.extend_algebraic F b)),
    AlgebraicSection.restrict_pullTail, AlgebraicSection.restrict_extend] at square
  erw [AlgebraicSection.restrict_pullTail,
    AlgebraicSection.restrict_pullBase θ F (AlgebraicSection.extend_algebraic F b),
    AlgebraicSection.restrict_extend] at square
  exact square

end MinervaOrder.FutureEvidence.BaseSubstitution

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.pullBase_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.pullBase_map

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.lift_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.lift_tail

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.motiveTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.motiveTail

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.motiveTail_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.motiveTail_hom

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.positiveTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.positiveTail

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.pullBase_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.pullBase_tail

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.body_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.body_tail
