import MinervaOrder.FutureEvidenceReturnRule

/-!
# Observations that retain the exact returned value

The graph stores the observation with its defining equation. Projection keeps
all original evidence; it does not turn witness erasure into a signed map.
-/

namespace MinervaOrder.FutureEvidence.ReturnObservation

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {A B : C ⥤ Type u} (observe : A ⟶ B)

def graph : C ⥤ Type u where
  obj c := { value : A.obj c × B.obj c // observe.app c value.1 = value.2 }
  map f := ↾fun value => ⟨⟨A.map f value.val.1, B.map f value.val.2⟩,
    (observe.naturality_apply f value.val.1).trans (congrArg (B.map f) value.property)⟩
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro value
    exact Subtype.ext (Prod.ext (A.map_id_apply c _) (B.map_id_apply c _))
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro value
    exact Subtype.ext (Prod.ext (A.map_comp_apply f g _) (B.map_comp_apply f g _))

def projection : graph observe ⟶ A where
  app _ := ↾fun value => value.val.1
  naturality _ _ _ := rfl

def annotate : A ⟶ graph observe where
  app c := ↾fun value => ⟨⟨value, observe.app c value⟩, rfl⟩
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro value
    apply Subtype.ext
    change (A.map f value, observe.app d (A.map f value)) =
      (A.map f value, B.map f (observe.app c value))
    exact Prod.ext rfl (observe.naturality_apply f value)

def annotationOver : Over.mk (𝟙 A) ⟶ Over.mk (projection observe) :=
  Over.homMk (annotate observe) rfl

def projectionOver : Over.mk (projection observe) ⟶ Over.mk (𝟙 A) :=
  Over.homMk (projection observe) (Category.comp_id _)

noncomputable abbrev motive := ReturnDisplay.positiveMotive (projection observe)

noncomputable abbrev positive := ReturnDisplay.positiveFamily (projection observe)

noncomputable def annotation : PositiveMap (ReturnAdmission.positiveFamily A) (positive observe) :=
  ReturnDisplay.positiveMap (𝟙 A) (annotationOver observe)

noncomputable def forget : PositiveMap (positive observe) (ReturnAdmission.positiveFamily A) :=
  ReturnDisplay.positiveMap (projection observe) (projectionOver observe)

theorem annotation_forget :
    (annotation observe).comp (forget observe) = PositiveMap.id (ReturnAdmission.positiveFamily A) := by
  rw [annotation, forget, ← ReturnDisplay.positiveMap_comp]
  have same : annotationOver observe ≫ projectionOver observe = 𝟙 (Over.mk (𝟙 A)) := by
    apply Over.OverMorphism.ext
    rfl
  rw [same]
  exact ReturnDisplay.positiveMap_id _

noncomputable def derivation :
    Derivation A (ReturnAdmission.tail A) (ReturnAdmission.negative A) (motive observe) (positive observe) :=
  .map (annotation observe) (ReturnAdmission.derivation A)

theorem interpret_pure (c : C) (a : A.obj c) :
    (derivation observe).interpret.val.app ⟨c, ⟨Behavior.pure a, PUnit.unit⟩⟩ PUnit.unit =
      Behavior.pure (B := ReturnDisplay.totalFamily (projection observe))
        (c := ⟨c, ⟨Behavior.pure a, PUnit.unit⟩⟩)
        ⟨(annotate observe).app c a, rfl⟩ := by
  change (annotation observe).map.f.app _
    ((ReturnAdmission.derivation A).interpret.val.app _ PUnit.unit) = _
  rw [ReturnAdmission.interpret_pure]
  exact ReturnDisplay.positiveMap_pure _ _ _ _

theorem forget_interpret :
    (derivation observe).interpret.val ≫ (forget observe).map.f =
      (ReturnAdmission.derivation A).interpret.val := by
  have maps := congrArg (fun h => h.map.f) (annotation_forget observe)
  change (annotation observe).map.f ≫ (forget observe).map.f = 𝟙 _ at maps
  change ((ReturnAdmission.derivation A).interpret.val ≫ (annotation observe).map.f) ≫ _ = _
  rw [Category.assoc, maps, Category.comp_id]

noncomputable def value (c : C) (R : Behavior A c) :
    Behavior (ReturnDisplay.family (projection observe)) ⟨c, R⟩ :=
  ((Algebra.freeReindex (totalProjection (ReturnAdmission.tail A))).app
    (ReturnDisplay.family (projection observe))).inv.f.app
      ⟨c, ⟨R, PUnit.unit⟩⟩ ((derivation observe).interpret.val.app ⟨c, ⟨R, PUnit.unit⟩⟩ PUnit.unit)

theorem value_pure (c : C) (a : A.obj c) :
    value observe c (Behavior.pure a) =
      Behavior.pure (B := ReturnDisplay.family (projection observe))
        (c := ⟨c, Behavior.pure a⟩) ⟨(annotate observe).app c a, rfl⟩ := by
  unfold value
  rw [interpret_pure]
  exact Behavior.extendContext_pure _ _ _

end MinervaOrder.FutureEvidence.ReturnObservation

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.graph

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.projection

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.annotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.annotate

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.annotationOver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.annotationOver

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.projectionOver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.projectionOver

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.motive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.motive

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.positive

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.annotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.annotation

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.forget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.forget

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.annotation_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.annotation_forget

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.derivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.derivation

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.interpret_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.interpret_pure

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.forget_interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.forget_interpret

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.value

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.value_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.value_pure
