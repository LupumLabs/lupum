import MinervaOrder.FutureEvidenceGraphBase

/-! The record comparison preserves the chosen signed positive transport. -/

namespace MinervaOrder.FutureEvidence.RecordControl

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement Assignment

universe u

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u} (θ : D ⟶ E)
  {A : E.Elements ⥤ Type u} (view : Readout A)

noncomputable def pulledAlgebra : Algebra (totalFunctor (context (baseReadout θ view))).Elements :=
  (Algebra.reindex (totalNatTrans (controlNegativePush θ view).map)).obj
    ((BaseSubstitution.motive θ (context view)).obj (monad.free.obj (record view)))

noncomputable def pulledMotive : PositiveFamily (tail (baseReadout θ view)) (pulledAlgebra θ view) :=
  (controlNegativePush θ view).positiveFamily (BaseSubstitution.positiveFamily θ (motive view))

noncomputable def signedBaseIso : monad.free.obj (record (baseReadout θ view)) ≅ pulledAlgebra θ view :=
  freeBaseIso θ view ≪≫ (Algebra.liftReindexPrecomposition θ
    (BaseSubstitution.lift θ (context view)) (totalNatTrans (controlBaseIso θ view).hom)).app
      (monad.free.obj (record view))

theorem signedBase_hom (x : (totalFunctor (context (baseReadout θ view))).Elements)
    (Z : Graph (baseReadout θ view) x) :
    (signedBaseIso θ view).hom.f.app x Z = graphBase θ view x Z := rfl

theorem signedBase_pure (x : (totalFunctor (context (baseReadout θ view))).Elements)
    (r : (record (baseReadout θ view)).obj x) :
    (signedBaseIso θ view).hom.f.app x (Behavior.pure r) =
      Behavior.pure (B := record view) ((recordBaseIso θ view).hom.app x r) := by
  have mapped := congrArg (fun f => f.app x r) (unit_natural (recordBaseIso θ view).hom)
  change Behavior.pure ((recordBaseIso θ view).hom.app x r) =
    (Behavior.pure r).map (recordBaseIso θ view).hom at mapped
  have cancel := congrArg (fun f => f.app x
    (Behavior.pure (B := record view) ((recordBaseIso θ view).hom.app x r)))
    (liftedContextIso θ (baseLift θ view) (record view)).hom_inv_id
  change (liftedContextIso θ (baseLift θ view) (record view)).inv.app x
    ((Behavior.pure r).map (recordBaseIso θ view).hom) = _
  rw [← mapped]
  exact cancel

noncomputable def tailBaseLift : tailContext (context (baseReadout θ view)) ⟶
    reindex θ (tailContext (context view)) :=
  (controlNegativePush θ view).onTail ≫ BaseSubstitution.liftPair θ (context view)

noncomputable def tailBaseValues : (tailContext (context (baseReadout θ view))).Elements ⥤
    (tailContext (context view)).Elements :=
  elementsLift (CategoryOfElements.map θ) (tailBaseLift θ view)

theorem tailBase_smaller :
    tailBaseLift θ view ≫ Functor.whiskerLeft (CategoryOfElements.map θ)
        (smallerTail (context view) (tail view)) =
      smallerTail (context (baseReadout θ view)) (tail (baseReadout θ view)) ≫ baseLift θ view := by
  ext c x
  exact Sigma.ext rfl (heq_of_eq (congrArg (fun f => f.app ⟨c, x.1⟩ x.2)
    (controlNegativePush θ view).preserves).symm)

theorem tailBase_larger :
    tailBaseLift θ view ≫ Functor.whiskerLeft (CategoryOfElements.map θ)
        (largerTail (context view)) =
      largerTail (context (baseReadout θ view)) ≫ baseLift θ view := rfl

theorem tailBase_smaller_obj (x : (tailContext (context (baseReadout θ view))).Elements) :
    (baseValues θ view).obj
        ((CategoryOfElements.map (smallerTail (context (baseReadout θ view))
          (tail (baseReadout θ view)))).obj x) =
      (CategoryOfElements.map (smallerTail (context view) (tail view))).obj
        ((tailBaseValues θ view).obj x) :=
  congrArg (fun f => (elementsLift (CategoryOfElements.map θ) f).obj x)
    (tailBase_smaller θ view).symm

private theorem record_heq {K : Type u} [Category.{u} K] {B : K ⥤ Type u} (v : Readout B)
    {x y : (totalFunctor (context v)).Elements} (same : x = y)
    (r : (record v).obj x) (s : (record v).obj y) (witness : HEq r.1.val s.1.val)
    (values : ∀ i j, i.val = j.val → r.2 i = s.2 j) : HEq r s := by
  subst y
  apply heq_of_eq
  rcases r with ⟨⟨a, ma⟩, rs⟩
  rcases s with ⟨⟨b, mb⟩, ss⟩
  have same := eq_of_heq witness
  dsimp only at same
  subst b
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  exact values i i rfl

private theorem family_cast_heq {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (same : X = Y) (x : K) (v : X.obj x) : HEq ((eqToHom same).app x v) v := by
  subst Y
  rfl

private theorem recordBaseInput_length
    (x : (tailContext (context (baseReadout θ view))).Elements)
    (w : (MembershipTransport.generators (context (baseReadout θ view))).obj
      ((CategoryOfElements.map (smallerTail (context (baseReadout θ view))
        (tail (baseReadout θ view)))).obj x)) :
    lookup (lengths view ((tail view).restriction.app
      ⟨(CategoryOfElements.map θ).obj x.1,
        ⟨x.2.1.lower.extendContext θ, x.2.1.upper.extendContext θ,
          x.2.1.included.extendContext θ⟩⟩ (extendControl θ view x.2.2))) (baseWitness θ w) =
      lookup (lengths (baseReadout θ view)
        ((tail (baseReadout θ view)).restriction.app ⟨x.1, x.2.1⟩ x.2.2)) w := by
  have control := congrArg (fun f => f.app ⟨x.1, x.2.1⟩ x.2.2)
    (controlNegativePush θ view).preserves
  exact (congrArg (fun s => lookup (lengths view s) (baseWitness θ w)) control).trans
    (length_baseWitness θ view _ w)

noncomputable def recordBaseInput (x : (tailContext (context (baseReadout θ view))).Elements)
    (r : (record (baseReadout θ view)).obj
      ((CategoryOfElements.map (smallerTail (context (baseReadout θ view))
        (tail (baseReadout θ view)))).obj x)) :
    (record view).obj ((CategoryOfElements.map (smallerTail (context view) (tail view))).obj
      ((tailBaseValues θ view).obj x)) :=
  ⟨baseWitness θ r.1, fun i => r.2 (Fin.cast (recordBaseInput_length θ view x r.1) i)⟩

theorem recordBaseInput_heq (x : (tailContext (context (baseReadout θ view))).Elements)
    (r : (record (baseReadout θ view)).obj
      ((CategoryOfElements.map (smallerTail (context (baseReadout θ view))
        (tail (baseReadout θ view)))).obj x)) :
    HEq (recordBaseInput θ view x r) ((recordBaseIso θ view).hom.app _ r) := by
  apply HEq.symm
  apply record_heq view (tailBase_smaller_obj θ view x) _ _ HEq.rfl
  intro i j same
  apply congrArg r.2
  exact Fin.ext same

theorem recordBase_transport (x : (tailContext (context (baseReadout θ view))).Elements)
    (r : (record (baseReadout θ view)).obj
      ((CategoryOfElements.map (smallerTail (context (baseReadout θ view))
        (tail (baseReadout θ view)))).obj x)) :
    (transport view).app ((tailBaseValues θ view).obj x) (recordBaseInput θ view x r) =
      (recordBaseIso θ view).hom.app _ ((transport (baseReadout θ view)).app x r) := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  congr 1

private theorem pure_heq {K : Type u} [Category.{u} K] {B : K ⥤ Type u}
    {x y : K} (same : x = y) {r : B.obj x} {s : B.obj y} (values : HEq r s) :
    HEq (Behavior.pure (B := B) r) (Behavior.pure (B := B) s) := by
  subst y
  cases values
  rfl

theorem pulledMotive_pure (x : (tailContext (context (baseReadout θ view))).Elements)
    (r : (record (baseReadout θ view)).obj
      ((CategoryOfElements.map (smallerTail (context (baseReadout θ view))
        (tail (baseReadout θ view)))).obj x)) :
    (pulledMotive θ view).transport.f.app x
        (Behavior.pure (B := record view) ((recordBaseIso θ view).hom.app _ r)) =
      Behavior.pure (B := record view)
        ((transport view).app ((tailBaseValues θ view).obj x) (recordBaseInput θ view x r)) := by
  let h := controlNegativePush θ view
  let P := (BaseSubstitution.motive θ (context view)).obj (monad.free.obj (record view))
  let same := congrArg (fun f => reindex f P.A) h.smaller_square.symm
  let v := (eqToHom same).app x (Behavior.pure (B := record view) ((recordBaseIso θ view).hom.app _ r))
  have moved : HEq v (Behavior.pure (B := record view) ((recordBaseIso θ view).hom.app _ r)) :=
    family_cast_heq same x _
  have input := pure_heq (B := record view) (tailBase_smaller_obj θ view x).symm
    (recordBaseInput_heq θ view x r)
  have aligned : v = Behavior.pure (B := record view) (recordBaseInput θ view x r) :=
    eq_of_heq (moved.trans input.symm)
  change (h.positiveTransport (BaseSubstitution.positiveTransport θ (motive view).transport)).f.app x _ = _
  rw [NegativeMap.positiveTransport_apply]
  change (transport view).free.f.app ((tailBaseValues θ view).obj x) v = _
  rw [aligned]
  exact (transport view).free_pure _ _

noncomputable def signedBaseForward :
    PositiveMap (motive (baseReadout θ view)) (pulledMotive θ view) where
  map := (signedBaseIso θ view).hom
  preserves := by
    apply Algebra.reindex_free_hom_ext _ (record (baseReadout θ view))
    intro x r
    change (pulledMotive θ view).transport.f.app x
        ((signedBaseIso θ view).hom.f.app _ (Behavior.pure r)) =
      (signedBaseIso θ view).hom.f.app _ ((transport (baseReadout θ view)).free.f.app x (Behavior.pure r))
    exact (congrArg ((pulledMotive θ view).transport.f.app x) (signedBase_pure θ view _ r)).trans
      ((pulledMotive_pure θ view x r).trans
        ((congrArg (Behavior.pure (B := record view)) (recordBase_transport θ view x r)).trans
          ((signedBase_pure θ view _ _).symm.trans
            (congrArg ((signedBaseIso θ view).hom.f.app _)
              ((transport (baseReadout θ view)).free_pure x r).symm))))

noncomputable def signedBaseBackward :
    PositiveMap (pulledMotive θ view) (motive (baseReadout θ view)) where
  map := (signedBaseIso θ view).inv
  preserves := by
    let e := signedBaseIso θ view
    let smaller := Algebra.reindex
      (smallerTail (context (baseReadout θ view)) (tail (baseReadout θ view)))
    let larger := Algebra.reindex (largerTail (context (baseReadout θ view)))
    have forward := (signedBaseForward θ view).preserves
    change smaller.map e.hom ≫ (pulledMotive θ view).transport =
      (motive (baseReadout θ view)).transport ≫ larger.map e.hom at forward
    apply (cancel_mono (larger.map e.hom)).mp
    calc
      (smaller.map e.inv ≫ (motive (baseReadout θ view)).transport) ≫ larger.map e.hom =
          smaller.map e.inv ≫ (smaller.map e.hom ≫ (pulledMotive θ view).transport) := by
        rw [Category.assoc, ← forward]
      _ = (pulledMotive θ view).transport := by
        rw [← Category.assoc, ← smaller.map_comp, e.inv_hom_id, smaller.map_id, Category.id_comp]
      _ = ((pulledMotive θ view).transport ≫ larger.map e.inv) ≫ larger.map e.hom := by
        rw [Category.assoc, ← larger.map_comp, e.inv_hom_id, larger.map_id, Category.comp_id]

theorem signedBase_forward_backward :
    (signedBaseForward θ view).comp (signedBaseBackward θ view) =
      PositiveMap.id (motive (baseReadout θ view)) :=
  PositiveMap.ext (signedBaseIso θ view).hom_inv_id

theorem signedBase_backward_forward :
    (signedBaseBackward θ view).comp (signedBaseForward θ view) =
      PositiveMap.id (pulledMotive θ view) :=
  PositiveMap.ext (signedBaseIso θ view).inv_hom_id

theorem signedBase_transport (x : (tailContext (context (baseReadout θ view))).Elements)
    (Z : Graph (baseReadout θ view)
      ((CategoryOfElements.map (smallerTail (context (baseReadout θ view))
        (tail (baseReadout θ view)))).obj x)) :
    (pulledMotive θ view).transport.f.app x (graphBase θ view _ Z) =
      graphBase θ view _ ((motive (baseReadout θ view)).transport.f.app x Z) :=
  (signedBaseForward θ view).preserves_apply x Z

end MinervaOrder.FutureEvidence.RecordControl

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.pulledAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.pulledAlgebra

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.pulledMotive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.pulledMotive

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.signedBaseIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.signedBaseIso

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.signedBase_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.signedBase_hom

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.signedBase_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.signedBase_pure

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.tailBaseLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.tailBaseLift

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.tailBaseValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.tailBaseValues

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.tailBase_smaller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.tailBase_smaller

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.tailBase_larger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.tailBase_larger

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.tailBase_smaller_obj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.tailBase_smaller_obj

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.recordBaseInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.recordBaseInput

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.recordBaseInput_heq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.recordBaseInput_heq

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.recordBase_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.recordBase_transport

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.pulledMotive_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.pulledMotive_pure

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.signedBaseForward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.signedBaseForward

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.signedBaseBackward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.signedBaseBackward

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.signedBase_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.signedBase_transport

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.signedBase_forward_backward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.signedBase_forward_backward

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.signedBase_backward_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.signedBase_backward_forward
