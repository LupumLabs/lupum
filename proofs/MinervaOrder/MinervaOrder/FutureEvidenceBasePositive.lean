import MinervaOrder.FutureEvidenceBaseSubstitution
import MinervaOrder.FutureEvidenceLiftedAlgebra

/-!
# Positive families under ordinary base substitution

The endpoint squares identify the reindexed native algebras before transport.
-/

namespace MinervaOrder.FutureEvidence.BaseSubstitution

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u} (θ : D ⟶ E)
  {A : E.Elements ⥤ Type u} (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u)

noncomputable def motive : Algebra (totalFunctor Θ).Elements ⥤
    Algebra (totalFunctor (native θ A ⋙ Θ)).Elements :=
  Algebra.liftReindex θ (lift θ Θ)

variable {Θ} {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}

noncomputable def positiveTransport (ρ : PositiveTransport Θ N P) :
    PositiveTransport (native θ A ⋙ Θ) (negativeTail θ N) ((motive θ Θ).obj P) :=
  (Algebra.liftReindexSquare θ (lift θ Θ) (liftPair θ Θ)
      (smallerTail (native θ A ⋙ Θ) (negativeTail θ N)) (smallerTail Θ N)
      (liftPair_smaller θ Θ N).symm).hom.app P ≫
    (Algebra.liftReindex θ (liftPair θ Θ)).map ρ ≫
      (Algebra.liftReindexSquare θ (lift θ Θ) (liftPair θ Θ)
        (largerTail (native θ A ⋙ Θ)) (largerTail Θ)
        (liftPair_larger θ Θ).symm).inv.app P

theorem positiveTransport_apply (ρ : PositiveTransport Θ N P)
    (x : (tailContext (native θ A ⋙ Θ)).Elements)
    (v : P.A.obj ((elementsLift (CategoryOfElements.map θ) (liftPair θ Θ) ⋙
      CategoryOfElements.map (smallerTail Θ N)).obj x)) :
    (positiveTransport θ ρ).f.app x v =
      ρ.f.app ((elementsLift (CategoryOfElements.map θ) (liftPair θ Θ)).obj x) v := rfl

private theorem eqToHom_cast {K : Type u} [Category.{u} K]
    {X Y : Algebra K} (h : X = Y) (x : K) (v : X.A.obj x) :
    (eqToHom h : X ⟶ Y).f.app x v = cast (congrArg (fun Q => Q.A.obj x) h) v := by
  subst h
  rfl

noncomputable def positiveFamily (F : PositiveFamily N P) :
    PositiveFamily (negativeTail θ N) ((motive θ Θ).obj P) where
  transport := positiveTransport θ F.transport
  identity := by
    apply (PositiveTransport.identity_apply_iff (positiveTransport θ F.transport)).mpr
    intro x v
    rw [positiveTransport_apply]
    exact (PositiveTransport.identity_apply_iff F.transport).mp F.identity
      ((elementsLift (CategoryOfElements.map θ) (lift θ Θ)).obj x) v
  composition := by
    apply (PositiveTransport.composition_apply_iff (positiveTransport θ F.transport)).mpr
    intro x v
    have h := (PositiveTransport.composition_apply_iff F.transport).mp F.composition
      ((elementsLift (CategoryOfElements.map θ) (liftTriple θ Θ)).obj x) v
    rw [positiveTransport_apply, positiveTransport_apply, positiveTransport_apply]
    rw [eqToHom_cast] at h ⊢
    exact h

noncomputable def positiveMap {Q : Algebra (totalFunctor Θ).Elements}
    {F : PositiveFamily N P} {G : PositiveFamily N Q} (h : PositiveMap F G) :
    PositiveMap (positiveFamily θ F) (positiveFamily θ G) where
  map := (motive θ Θ).map h.map
  preserves := by
    apply Monad.Algebra.Hom.ext
    ext x v
    exact h.preserves_apply ((elementsLift (CategoryOfElements.map θ) (liftPair θ Θ)).obj x) v

theorem positiveMap_id (F : PositiveFamily N P) :
    positiveMap θ (PositiveMap.id F) = PositiveMap.id (positiveFamily θ F) := rfl

theorem positiveMap_comp {Q T : Algebra (totalFunctor Θ).Elements}
    {F : PositiveFamily N P} {G : PositiveFamily N Q} {H : PositiveFamily N T}
    (h : PositiveMap F G) (k : PositiveMap G H) :
    positiveMap θ (h.comp k) = (positiveMap θ h).comp (positiveMap θ k) := rfl

end MinervaOrder.FutureEvidence.BaseSubstitution

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.motive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.motive

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.positiveTransport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.positiveTransport

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.positiveTransport_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.positiveTransport_apply

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.positiveFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.positiveFamily

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.positiveMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.positiveMap

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.positiveMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.positiveMap_id

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.positiveMap_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.positiveMap_comp
