import MinervaOrder.FutureEvidenceKleisliRefinement
import MinervaOrder.FutureEvidencePositiveFamily

/-!
# Positive native algebra transport along Kleisli maps

The telescope squares identify both endpoints before algebra reindexing.
Identity and composition retain the restricted dependent tail.
-/

namespace MinervaOrder.FutureEvidence.KleisliRefinement

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {A B : C ⥤ Type u}
  (g : A ⟶ FutureEvidence.diagram B)
  {Θ : (FutureEvidence.diagram B).Elements ⥤ Type u}
  {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}

noncomputable def positiveTransport (ρ : PositiveTransport Θ N P) :
    PositiveTransport (reindex (Safety.kleisli g) Θ) (negativeTail g N)
      ((Algebra.reindex (lift g Θ)).obj P) :=
  (Algebra.reindexComposition
      (smallerTail (reindex (Safety.kleisli g) Θ) (negativeTail g N)) (lift g Θ)).inv.app P ≫
    eqToHom (congrArg (fun f => (Algebra.reindex f).obj P) (liftPair_smaller g Θ N).symm) ≫
      ρ.pull (liftPair g Θ) ≫
        eqToHom (congrArg (fun f => (Algebra.reindex f).obj P) (liftPair_larger g Θ)) ≫
          (Algebra.reindexComposition
            (largerTail (reindex (Safety.kleisli g) Θ)) (lift g Θ)).hom.app P

theorem positiveTransport_apply (ρ : PositiveTransport Θ N P)
    (x : (tailContext (reindex (Safety.kleisli g) Θ)).Elements)
    (v : P.A.obj ((CategoryOfElements.map (liftPair g Θ ≫ smallerTail Θ N)).obj x)) :
    (positiveTransport g ρ).f.app x v =
      ρ.f.app ((CategoryOfElements.map (liftPair g Θ)).obj x) v := rfl

private theorem eqToHom_cast {X Y : Algebra C} (h : X = Y) (x : C) (v : X.A.obj x) :
    (eqToHom h : X ⟶ Y).f.app x v = cast (congrArg (fun Q => Q.A.obj x) h) v := by
  subst h
  rfl

noncomputable def positiveFamily (F : PositiveFamily N P) :
    PositiveFamily (negativeTail g N) ((Algebra.reindex (lift g Θ)).obj P) where
  transport := positiveTransport g F.transport
  identity := by
    apply (PositiveTransport.identity_apply_iff (positiveTransport g F.transport)).mpr
    intro x v
    rw [positiveTransport_apply]
    exact (PositiveTransport.identity_apply_iff F.transport).mp F.identity
      ((CategoryOfElements.map (lift g Θ)).obj x) v
  composition := by
    apply (PositiveTransport.composition_apply_iff (positiveTransport g F.transport)).mpr
    intro x v
    have h := (PositiveTransport.composition_apply_iff F.transport).mp F.composition
      ((CategoryOfElements.map (liftTriple g Θ)).obj x) v
    rw [positiveTransport_apply, positiveTransport_apply, positiveTransport_apply]
    rw [eqToHom_cast] at h ⊢
    exact h

noncomputable def positiveMap {Q : Algebra (totalFunctor Θ).Elements}
    {F : PositiveFamily N P} {G : PositiveFamily N Q} (h : PositiveMap F G) :
    PositiveMap (positiveFamily g F) (positiveFamily g G) where
  map := (Algebra.reindex (lift g Θ)).map h.map
  preserves := by
    apply Monad.Algebra.Hom.ext
    ext x v
    exact h.preserves_apply ((CategoryOfElements.map (liftPair g Θ)).obj x) v

theorem positiveMap_id (F : PositiveFamily N P) :
    positiveMap g (PositiveMap.id F) = PositiveMap.id (positiveFamily g F) := rfl

theorem positiveMap_comp {Q T : Algebra (totalFunctor Θ).Elements}
    {F : PositiveFamily N P} {G : PositiveFamily N Q} {H : PositiveFamily N T}
    (h : PositiveMap F G) (k : PositiveMap G H) :
    positiveMap g (h.comp k) = (positiveMap g h).comp (positiveMap g k) := rfl

end MinervaOrder.FutureEvidence.KleisliRefinement

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.positiveTransport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.positiveTransport

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.positiveTransport_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.positiveTransport_apply

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.positiveFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.positiveFamily

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.positiveMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.positiveMap

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.positiveMap_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.positiveMap_id

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.positiveMap_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.positiveMap_comp
