import MinervaOrder.FutureEvidenceControlledRecord

/-!
# A common free record graph with computed projections

Only the common tail is stored. Source and target tails are its direct images;
their displayed relation retains that same tail as evidence.
-/

namespace MinervaOrder.FutureEvidence.RecordControl

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement Assignment DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u} (view : Readout A)

abbrev Graph (x : (totalFunctor (context view)).Elements) := Behavior (record view) x

noncomputable def sourceMap : PositiveMap (motive view) (motive view) :=
  PositiveMap.id (motive view)

noncomputable def targetMap : PositiveMap (motive view) (motive view) :=
  (complementMap view).free

def source {x : (totalFunctor (context view)).Elements} (Z : Graph view x) :
    Behavior (record view) x := Z

noncomputable def target {x : (totalFunctor (context view)).Elements} (Z : Graph view x) :
    Behavior (record view) x := Z.map (complement view)

def Relation {x : (totalFunctor (context view)).Elements}
    (X Y : Behavior (record view) x) :=
  {Z : Graph view x // source view Z = X ∧ target view Z = Y}

noncomputable def presentation (x : (totalFunctor (context view)).Elements) :
    Graph view x ≃ Σ X : Behavior (record view) x,
      Σ Y : Behavior (record view) x, Relation view X Y where
  toFun Z := ⟨source view Z, target view Z, ⟨Z, rfl, rfl⟩⟩
  invFun pair := pair.2.2.val
  left_inv _ := rfl
  right_inv pair := by
    rcases pair with ⟨X, Y, Z, hs, ht⟩
    subst X
    subst Y
    rfl

theorem source_action (x : (totalFunctor (context view)).Elements)
    (Z : Behavior (FutureEvidence.diagram (record view)) x) :
    source view Z.join = (Z.map (sourceMap view).map.f).join :=
  Algebra.hom_action (sourceMap view).map x Z

theorem target_action (x : (totalFunctor (context view)).Elements)
    (Z : Behavior (FutureEvidence.diagram (record view)) x) :
    target view Z.join = (Z.map (targetMap view).map.f).join :=
  Algebra.hom_action (targetMap view).map x Z

open scoped Classical in
theorem target_future {x y : (totalFunctor (context view)).Elements} (h : x ⟶ y)
    (Z : Graph view x) :
    (target view Z).app h = (Z.app h).image ((complement view).app y) := rfl

theorem target_restrict {x y : (totalFunctor (context view)).Elements} (h : x ⟶ y)
    (Z : Graph view x) : target view (Z.restrict h) = (target view Z).restrict h := rfl

theorem target_signed (p : (tailContext (context view)).Elements)
    (Z : Behavior (record view)
      ((CategoryOfElements.map (smallerTail (context view) (tail view))).obj p)) :
    (motive view).transport.f.app p (target view Z) =
      target view ((motive view).transport.f.app p Z) :=
  (targetMap view).preserves_apply p Z

theorem target_extend (b : Body (monad.free.obj (record view))) :
    extend (motive view) b ≫ (targetMap view).map.f =
      extend (motive view) (mapBody (targetMap view).map b) :=
  extend_map (targetMap view) b

noncomputable def fillBody (entry : A ⟶ bits C) : Body (monad.free.obj (record view)) :=
  mapBody (monad.free.map (fill view entry)) (membershipBody (context view))

theorem fill_chosen (entry : A ⟶ bits C) (x : (totalFunctor (context view)).Elements)
    (w : (MembershipTransport.generators (context view)).obj x) :
    (chosenMap (motive view) (fillBody view entry)).app x w =
      Behavior.pure (B := record view) ((fill view entry).app x w) := by
  have law := congrArg (fun k => k.app x w)
    (chosenMap_map (fillingMap view entry).free (membershipBody (context view)))
  have base := congrArg (fun k => k.app x w) (membership_chosenMap (context view) (tail view))
  have moved := congrArg (fun k => k.app x w) (unit_natural (fill view entry))
  exact (law.symm.trans
    (congrArg (fun v => (monad.free.map (fill view entry)).f.app x v) base)).trans moved.symm

theorem mem_fill_evidence_iff (entry : A ⟶ bits C) (x : (totalFunctor (context view)).Elements)
    (Z : Graph view x) :
    Z ∈ (evidence (motive view) (fillBody view entry)).app x ↔
      ∃ w : (MembershipTransport.generators (context view)).obj x,
        Behavior.pure (B := record view) ((fill view entry).app x w) = Z := by
  exact (DependentExtension.mem_evidence_iff (motive view) (fillBody view entry) x Z).trans
    (exists_congr fun w => iff_of_eq (congrArg (fun v => v = Z) (fill_chosen view entry x w)))

end MinervaOrder.FutureEvidence.RecordControl

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Graph

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.sourceMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.sourceMap

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.targetMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.targetMap

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.source

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.target

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Relation

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.presentation

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.source_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.source_action

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.target_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.target_action

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.target_future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.target_future

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.target_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.target_restrict

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.target_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.target_signed

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.target_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.target_extend

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.fillBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.fillBody

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.fill_chosen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.fill_chosen

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.mem_fill_evidence_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.mem_fill_evidence_iff
