import MinervaOrder.FutureEvidenceControlledGraph
import MinervaOrder.FutureEvidenceKleisliValue
import MinervaOrder.FutureEvidenceNestedExtension

/-! Controlled records pull back through the full producer behavior and its dependent body. -/

namespace MinervaOrder.FutureEvidence.RecordControl

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement Assignment DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {A B : C ⥤ Type u}
  (g : A ⟶ FutureEvidence.diagram B) (view : Readout B)

noncomputable def kleisliContext : (FutureEvidence.diagram A).Elements ⥤ Type u :=
  reindex (Safety.kleisli g) (context view)

noncomputable def kleisliRecord : (totalFunctor (kleisliContext g view)).Elements ⥤ Type u :=
  reindex (KleisliRefinement.lift g (context view)) (record view)

noncomputable def kleisliFamily :
    PositiveValueFamily (KleisliRefinement.negativeTail g (tail view)) (kleisliRecord g view) :=
  KleisliRefinement.valueFamily g (recordFamily view)

noncomputable def kleisliMotive :
    PositiveFamily (KleisliRefinement.negativeTail g (tail view))
      (monad.free.obj (kleisliRecord g view)) :=
  (kleisliFamily g view).free

theorem kleisli_transport (p : (tailContext (kleisliContext g view)).Elements)
    (r : (kleisliRecord g view).obj ((CategoryOfElements.map
      (smallerTail (kleisliContext g view) (KleisliRefinement.negativeTail g (tail view)))).obj p)) :
    (kleisliFamily g view).transport.app p r =
      ⟨(MembershipTransport.inclusion (context view) (tail view)).app
        ((CategoryOfElements.map (KleisliRefinement.liftPair g (context view))).obj p) r.1, r.2⟩ := rfl

theorem kleisli_transport_record (p : (tailContext (kleisliContext g view)).Elements)
    (r : (kleisliRecord g view).obj ((CategoryOfElements.map
      (smallerTail (kleisliContext g view) (KleisliRefinement.negativeTail g (tail view)))).obj p)) :
    ((kleisliFamily g view).transport.app p r).1.val = r.1.val := rfl

theorem kleisli_transport_payload (p : (tailContext (kleisliContext g view)).Elements)
    (r : (kleisliRecord g view).obj ((CategoryOfElements.map
      (smallerTail (kleisliContext g view) (KleisliRefinement.negativeTail g (tail view)))).obj p)) :
    ((kleisliFamily g view).transport.app p r).2 = r.2 := rfl

noncomputable def kleisliFreeIso :
    monad.free.obj (kleisliRecord g view) ≅
      (Algebra.reindex (KleisliRefinement.lift g (context view))).obj (monad.free.obj (record view)) :=
  KleisliRefinement.freeIso g (record view)

noncomputable def kleisliForward :
    PositiveMap (kleisliMotive g view) (KleisliRefinement.positiveFamily g (motive view)) :=
  KleisliRefinement.freeForward g (recordFamily view)

noncomputable def kleisliBackward :
    PositiveMap (KleisliRefinement.positiveFamily g (motive view)) (kleisliMotive g view) :=
  KleisliRefinement.freeBackward g (recordFamily view)

abbrev KleisliGraph (x : (totalFunctor (kleisliContext g view)).Elements) :=
  Behavior (kleisliRecord g view) x

noncomputable def kleisliGraph (x : (totalFunctor (kleisliContext g view)).Elements) :
    KleisliGraph g view x ≃ Graph view ((CategoryOfElements.map
      (KleisliRefinement.lift g (context view))).obj x) where
  toFun := (kleisliFreeIso g view).hom.f.app x
  invFun := (kleisliFreeIso g view).inv.f.app x
  left_inv Z := congrArg (fun f => f.f.app x Z) (kleisliFreeIso g view).hom_inv_id
  right_inv Z := congrArg (fun f => f.f.app x Z) (kleisliFreeIso g view).inv_hom_id

theorem kleisliGraph_action (x : (totalFunctor (kleisliContext g view)).Elements)
    (Z : Behavior (FutureEvidence.diagram (kleisliRecord g view)) x) :
    kleisliGraph g view x Z.join =
      ((Algebra.reindex (KleisliRefinement.lift g (context view))).obj
        (monad.free.obj (record view))).a.app x (Z.map (kleisliFreeIso g view).hom.f) :=
  Algebra.hom_action (kleisliFreeIso g view).hom x Z

theorem kleisliGraph_precompose (x : (totalFunctor (kleisliContext g view)).Elements)
    (Z : KleisliGraph g view x) :
    (kleisliGraph g view x Z).precompose
      (CategoryOfElements.map (KleisliRefinement.lift g (context view))) = Z :=
  Behavior.precompose_extendContext (KleisliRefinement.lift g (context view)) Z

theorem kleisliGraph_future {x y : (totalFunctor (kleisliContext g view)).Elements}
    (h : x ⟶ y) (Z : KleisliGraph g view x) :
    (kleisliGraph g view x Z).app
      ((CategoryOfElements.map (KleisliRefinement.lift g (context view))).map h) = Z.app h :=
  congrArg (fun Q => Q.app h) (kleisliGraph_precompose g view x Z)

theorem kleisliGraph_restrict {x y : (totalFunctor (kleisliContext g view)).Elements}
    (h : x ⟶ y) (Z : KleisliGraph g view x) :
    kleisliGraph g view y (Z.restrict h) =
      (kleisliGraph g view x Z).restrict
        ((CategoryOfElements.map (KleisliRefinement.lift g (context view))).map h) :=
  (kleisliFreeIso g view).hom.f.naturality_apply h Z

theorem kleisliGraph_signed (p : (tailContext (kleisliContext g view)).Elements)
    (Z : KleisliGraph g view ((CategoryOfElements.map (smallerTail (kleisliContext g view)
      (KleisliRefinement.negativeTail g (tail view)))).obj p)) :
    (KleisliRefinement.positiveFamily g (motive view)).transport.f.app p (kleisliGraph g view _ Z) =
      kleisliGraph g view _ ((kleisliMotive g view).transport.f.app p Z) :=
  (kleisliForward g view).preserves_apply p Z

noncomputable def kleisliTargetMap : PositiveMap (kleisliMotive g view) (kleisliMotive g view) :=
  (KleisliRefinement.valueMap g (complementMap view)).free

theorem kleisliGraph_target (x : (totalFunctor (kleisliContext g view)).Elements)
    (Z : KleisliGraph g view x) :
    kleisliGraph g view x ((kleisliTargetMap g view).map.f.app x Z) =
      target view (kleisliGraph g view x Z) :=
  (congrArg (fun h => h.map.f.app x Z)
    (KleisliRefinement.freeForward_natural g (complementMap view))).symm

def KleisliRelation {x : (totalFunctor (kleisliContext g view)).Elements}
    (X Y : KleisliGraph g view x) :=
  {Z : KleisliGraph g view x // Z = X ∧ (kleisliTargetMap g view).map.f.app x Z = Y}

noncomputable def kleisliRelation (x : (totalFunctor (kleisliContext g view)).Elements)
    (X Y : KleisliGraph g view x) :
    KleisliRelation g view X Y ≃ Relation view (kleisliGraph g view x X) (kleisliGraph g view x Y) where
  toFun Z := ⟨kleisliGraph g view x Z.val, by
    constructor
    · exact congrArg (kleisliGraph g view x) Z.property.1
    · exact (kleisliGraph_target g view x Z.val).symm.trans
        (congrArg (kleisliGraph g view x) Z.property.2)⟩
  invFun Z := ⟨(kleisliGraph g view x).symm Z.val, by
    constructor
    · apply (kleisliGraph g view x).injective
      exact ((kleisliGraph g view x).apply_symm_apply Z.val).trans Z.property.1
    · apply (kleisliGraph g view x).injective
      rw [kleisliGraph_target, (kleisliGraph g view x).apply_symm_apply]
      exact Z.property.2⟩
  left_inv Z := Subtype.ext ((kleisliGraph g view x).symm_apply_apply Z.val)
  right_inv Z := Subtype.ext ((kleisliGraph g view x).apply_symm_apply Z.val)

noncomputable def kleisliBody (b : Body (monad.free.obj (record view))) :
    Body (monad.free.obj (kleisliRecord g view)) :=
  mapBody (kleisliFreeIso g view).inv (NestedExtension.body g (extend (motive view) b))

theorem kleisliBody_forward (b : Body (monad.free.obj (record view))) :
    mapBody (kleisliFreeIso g view).hom (kleisliBody g view b) =
      NestedExtension.body g (extend (motive view) b) := by
  unfold kleisliBody
  rw [mapBody_comp, (kleisliFreeIso g view).inv_hom_id, mapBody_id]

theorem kleisliBody_extend (b : Body (monad.free.obj (record view))) :
    extend (kleisliMotive g view) (kleisliBody g view b) =
      NestedExtension.pulledSection g (extend (motive view) b) ≫ (kleisliFreeIso g view).inv.f :=
  (extend_map (kleisliBackward g view) (NestedExtension.body g (extend (motive view) b))).symm.trans
    (congrArg (fun s => s ≫ (kleisliFreeIso g view).inv.f)
      (NestedExtension.composition g (motive view) b))

theorem kleisliGraph_extend (b : Body (monad.free.obj (record view)))
    (x : (totalFunctor (kleisliContext g view)).Elements) :
    kleisliGraph g view x ((extend (kleisliMotive g view) (kleisliBody g view b)).app x PUnit.unit) =
      (extend (motive view) b).app
        ((CategoryOfElements.map (KleisliRefinement.lift g (context view))).obj x) PUnit.unit := by
  have law := congrArg (fun s => s.app x PUnit.unit) (kleisliBody_extend g view b)
  exact (congrArg (kleisliGraph g view x) law).trans
    ((kleisliGraph g view x).apply_symm_apply _)

theorem kleisliBody_extend_future (b : Body (monad.free.obj (record view)))
    {x y : (totalFunctor (kleisliContext g view)).Elements} (h : x ⟶ y) :
    ((extend (kleisliMotive g view) (kleisliBody g view b)).app x PUnit.unit).app h =
      ((extend (motive view) b).app
        ((CategoryOfElements.map (KleisliRefinement.lift g (context view))).obj x) PUnit.unit).app
          ((CategoryOfElements.map (KleisliRefinement.lift g (context view))).map h) :=
  (kleisliGraph_future g view h _).symm.trans
    (congrArg (fun Z => Z.app ((CategoryOfElements.map
      (KleisliRefinement.lift g (context view))).map h)) (kleisliGraph_extend g view b x))

end MinervaOrder.FutureEvidence.RecordControl

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliContext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliContext

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliRecord

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliFamily

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliMotive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliMotive

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisli_transport_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisli_transport_record

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisli_transport_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisli_transport_payload

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliFreeIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliFreeIso

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliForward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliForward

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliBackward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliBackward

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliGraph

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliGraph

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliGraph_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliGraph_action

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliGraph_precompose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliGraph_precompose

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliGraph_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliGraph_future

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliGraph_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliGraph_restrict

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliGraph_signed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliGraph_signed

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliTargetMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliTargetMap

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliGraph_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliGraph_target

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliRelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliRelation

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliRelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliRelation

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliBody

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliBody_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliBody_forward

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliBody_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliBody_extend

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliGraph_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliGraph_extend

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisliBody_extend_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisliBody_extend_future

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.kleisli_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.kleisli_transport
