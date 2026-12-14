import MinervaOrder.FutureEvidenceKleisliPositive
import MinervaOrder.FutureEvidencePositiveFree

/-! Positive value pullback commutes with the free algebra along actual Kleisli maps. -/

namespace MinervaOrder.FutureEvidence.KleisliRefinement

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {A B : C ⥤ Type u}
  (g : A ⟶ FutureEvidence.diagram B)
  {Θ : (FutureEvidence.diagram B).Elements ⥤ Type u}
  {N : NegativeTail Θ} {D E : (totalFunctor Θ).Elements ⥤ Type u}

noncomputable def valueTransport (ρ : PositiveValueTransport N D) :
    PositiveValueTransport (negativeTail g N) (reindex (lift g Θ) D) :=
  ρ.pull (liftPair g Θ)

theorem valueTransport_apply (ρ : PositiveValueTransport N D)
    (x : (tailContext (reindex (Safety.kleisli g) Θ)).Elements)
    (v : D.obj ((CategoryOfElements.map (liftPair g Θ ≫ smallerTail Θ N)).obj x)) :
    (valueTransport g ρ).app x v =
      ρ.app ((CategoryOfElements.map (liftPair g Θ)).obj x) v := rfl

private theorem family_cast {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (same : X = Y) (x : K) (v : X.obj x) :
    (eqToHom same).app x v = cast (congrArg (fun F => F.obj x) same) v := by
  subst Y
  rfl

noncomputable def valueFamily (F : PositiveValueFamily N D) :
    PositiveValueFamily (negativeTail g N) (reindex (lift g Θ) D) where
  transport := valueTransport g F.transport
  identity := by
    apply (PositiveValueTransport.identity_apply_iff _).mpr
    intro x v
    exact (PositiveValueTransport.identity_apply_iff F.transport).mp F.identity
      ((CategoryOfElements.map (lift g Θ)).obj x) v
  composition := by
    apply (PositiveValueTransport.composition_apply_iff _).mpr
    intro x v
    have h := (PositiveValueTransport.composition_apply_iff F.transport).mp F.composition
      ((CategoryOfElements.map (liftTriple g Θ)).obj x) v
    rw [family_cast] at h ⊢
    exact h

noncomputable def valueMap {F : PositiveValueFamily N D} {G : PositiveValueFamily N E}
    (h : PositiveValueMap F G) : PositiveValueMap (valueFamily g F) (valueFamily g G) where
  map := Functor.whiskerLeft (CategoryOfElements.map (lift g Θ)) h.map
  preserves := by
    ext x v
    exact h.preserves_apply ((CategoryOfElements.map (liftPair g Θ)).obj x) v

theorem valueMap_id (F : PositiveValueFamily N D) :
    valueMap g (PositiveValueMap.id F) = PositiveValueMap.id (valueFamily g F) := rfl

theorem valueMap_comp {T : (totalFunctor Θ).Elements ⥤ Type u}
    {F : PositiveValueFamily N D} {G : PositiveValueFamily N E} {H : PositiveValueFamily N T}
    (h : PositiveValueMap F G) (k : PositiveValueMap G H) :
    valueMap g (h.comp k) = (valueMap g h).comp (valueMap g k) := rfl

noncomputable def freeIso (D : (totalFunctor Θ).Elements ⥤ Type u) :
    monad.free.obj (reindex (lift g Θ) D) ≅
      (Algebra.reindex (lift g Θ)).obj (monad.free.obj D) :=
  ((Algebra.freeReindex (lift g Θ)).app D).symm

theorem freeIso_pure (x : (totalFunctor (reindex (Safety.kleisli g) Θ)).Elements)
    (v : (reindex (lift g Θ) D).obj x) :
    (freeIso g D).hom.f.app x (Behavior.pure v) = Behavior.pure (B := D) v :=
  Behavior.extendContext_pure (lift g Θ) x v

noncomputable def freeForward (F : PositiveValueFamily N D) :
    PositiveMap (valueFamily g F).free (positiveFamily g F.free) where
  map := (freeIso g D).hom
  preserves := by
    apply Algebra.reindex_free_hom_ext _ (reindex (lift g Θ) D)
    intro x v
    change (positiveFamily g F.free).transport.f.app x
        ((freeIso g D).hom.f.app _ (Behavior.pure v)) =
      (freeIso g D).hom.f.app _ ((valueTransport g F.transport).free.f.app x (Behavior.pure v))
    have first := freeIso_pure g
      ((CategoryOfElements.map (smallerTail (reindex (Safety.kleisli g) Θ) (negativeTail g N))).obj x) v
    have moved := F.transport.free_pure ((CategoryOfElements.map (liftPair g Θ)).obj x) v
    have localMoved := (valueTransport g F.transport).free_pure x v
    have last := freeIso_pure g
      ((CategoryOfElements.map (largerTail (reindex (Safety.kleisli g) Θ))).obj x)
      ((valueTransport g F.transport).app x v)
    exact (congrArg ((positiveFamily g F.free).transport.f.app x) first).trans
      (moved.trans ((congrArg ((freeIso g D).hom.f.app _) localMoved).trans last).symm)

noncomputable def freeBackward (F : PositiveValueFamily N D) :
    PositiveMap (positiveFamily g F.free) (valueFamily g F).free where
  map := (freeIso g D).inv
  preserves := by
    let e := freeIso g D
    let smaller := Algebra.reindex (smallerTail (reindex (Safety.kleisli g) Θ) (negativeTail g N))
    let larger := Algebra.reindex (largerTail (reindex (Safety.kleisli g) Θ))
    have forward := (freeForward g F).preserves
    change smaller.map e.hom ≫ (positiveFamily g F.free).transport =
      (valueFamily g F).free.transport ≫ larger.map e.hom at forward
    apply (cancel_mono (larger.map e.hom)).mp
    calc
      (smaller.map e.inv ≫ (valueFamily g F).free.transport) ≫ larger.map e.hom =
          smaller.map e.inv ≫ (smaller.map e.hom ≫ (positiveFamily g F.free).transport) := by
        rw [Category.assoc, ← forward]
      _ = (positiveFamily g F.free).transport := by
        rw [← Category.assoc, ← smaller.map_comp, e.inv_hom_id, smaller.map_id, Category.id_comp]
      _ = ((positiveFamily g F.free).transport ≫ larger.map e.inv) ≫ larger.map e.hom := by
        rw [Category.assoc, ← larger.map_comp, e.inv_hom_id, larger.map_id, Category.comp_id]

theorem free_forward_backward (F : PositiveValueFamily N D) :
    (freeForward g F).comp (freeBackward g F) = PositiveMap.id (valueFamily g F).free :=
  PositiveMap.ext (freeIso g D).hom_inv_id

theorem free_backward_forward (F : PositiveValueFamily N D) :
    (freeBackward g F).comp (freeForward g F) = PositiveMap.id (positiveFamily g F.free) :=
  PositiveMap.ext (freeIso g D).inv_hom_id

theorem freeForward_natural {F : PositiveValueFamily N D} {G : PositiveValueFamily N E}
    (h : PositiveValueMap F G) :
    (freeForward g F).comp (positiveMap g h.free) =
      (valueMap g h).free.comp (freeForward g G) :=
  PositiveMap.ext ((Algebra.freeReindex (lift g Θ)).inv.naturality h.map).symm

end MinervaOrder.FutureEvidence.KleisliRefinement

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.valueTransport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.valueTransport

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.valueTransport_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.valueTransport_apply

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.valueFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.valueFamily

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.valueMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.valueMap

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.valueMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.valueMap_id

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.valueMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.valueMap_comp

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.freeIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.freeIso

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.freeIso_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.freeIso_pure

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.freeForward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.freeForward

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.freeBackward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.freeBackward

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.free_forward_backward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.free_forward_backward

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.free_backward_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.free_backward_forward

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.freeForward_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.freeForward_natural
