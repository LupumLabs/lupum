import MinervaOrder.FutureEvidenceReturnObservation

/-!
# Conservative composition of retained observations

A graph annotation is recoverable from the original value at every future.
Its signed isomorphism preserves the exact-return witness, not merely its label.
-/

namespace MinervaOrder.FutureEvidence.ReturnObservation

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {A B D E : C ⥤ Type u}
    (observe : A ⟶ B)

theorem projection_annotation : projection observe ≫ annotate observe = 𝟙 (graph observe) := by
  ext c value
  apply Subtype.ext
  exact Prod.ext rfl value.property

theorem forget_annotation :
    (forget observe).comp (annotation observe) = PositiveMap.id (positive observe) := by
  rw [forget, annotation, ← ReturnDisplay.positiveMap_comp]
  have same : projectionOver observe ≫ annotationOver observe = 𝟙 (Over.mk (projection observe)) := by
    apply Over.OverMorphism.ext
    exact projection_annotation observe
  rw [same]
  exact ReturnDisplay.positiveMap_id _

noncomputable def annotationIso : ReturnAdmission.positiveMotive A ≅ motive observe where
  hom := (annotation observe).map
  inv := (forget observe).map
  hom_inv_id := congrArg PositiveMap.map (annotation_forget observe)
  inv_hom_id := congrArg PositiveMap.map (forget_annotation observe)

/-- Every signed eliminator factors through the unannotated exact-return evidence. -/
noncomputable def outgoingEquiv {P : Algebra (totalFunctor (ReturnAdmission.tail A)).Elements}
    (F : PositiveFamily (ReturnDisplay.negative A) P) :
    PositiveMap (ReturnAdmission.positiveFamily A) F ≃ PositiveMap (positive observe) F where
  toFun h := (forget observe).comp h
  invFun h := (annotation observe).comp h
  left_inv h := by
    apply PositiveMap.ext
    change (annotation observe).map ≫ ((forget observe).map ≫ h.map) = h.map
    have cancel := congrArg PositiveMap.map (annotation_forget observe)
    change (annotation observe).map ≫ (forget observe).map = 𝟙 _ at cancel
    rw [← Category.assoc, cancel, Category.id_comp]
  right_inv h := by
    apply PositiveMap.ext
    change (forget observe).map ≫ ((annotation observe).map ≫ h.map) = h.map
    have cancel := congrArg PositiveMap.map (forget_annotation observe)
    change (forget observe).map ≫ (annotation observe).map = 𝟙 _ at cancel
    rw [← Category.assoc, cancel, Category.id_comp]

/-- Replacement retains the original value; it need not recover one observation from another. -/
noncomputable def change (other : A ⟶ D) : PositiveMap (positive observe) (positive other) :=
  (forget observe).comp (annotation other)

theorem change_pure (other : A ⟶ D) (x : (totalFunctor (ReturnAdmission.tail A)).Elements)
    (w : (ReturnDisplay.totalFamily (projection observe)).obj x) :
    (change observe other).map.f.app x (Behavior.pure w) =
      Behavior.pure (B := ReturnDisplay.totalFamily (projection other))
        ⟨(annotate other).app x.1 w.val.val.1, w.property⟩ := by
  have first := ReturnDisplay.positiveMap_pure (projection observe) (projectionOver observe) x w
  have second := ReturnDisplay.positiveMap_pure (𝟙 A) (annotationOver other) x
    ((ReturnDisplay.totalMap (projection observe) (projectionOver observe)).app x w)
  exact (congrArg ((annotation other).map.f.app x) first).trans second

theorem change_self : change observe observe = PositiveMap.id (positive observe) :=
  forget_annotation observe

theorem change_comp (other : A ⟶ D) (last : A ⟶ E) :
    (change observe other).comp (change other last) = change observe last := by
  apply PositiveMap.ext
  change ((forget observe).map ≫ (annotation other).map) ≫
    ((forget other).map ≫ (annotation last).map) = _
  have cancel := congrArg PositiveMap.map (annotation_forget other)
  change (annotation other).map ≫ (forget other).map = 𝟙 _ at cancel
  rw [Category.assoc, ← Category.assoc (annotation other).map, cancel, Category.id_comp]
  rfl

theorem change_inverse (other : A ⟶ D) :
    (change observe other).comp (change other observe) = PositiveMap.id (positive observe) := by
  rw [change_comp, change_self]

theorem annotation_change (other : A ⟶ D) :
    (annotation observe).comp (change observe other) = annotation other := by
  apply PositiveMap.ext
  change (annotation observe).map ≫ ((forget observe).map ≫ (annotation other).map) = _
  have cancel := congrArg PositiveMap.map (annotation_forget observe)
  change (annotation observe).map ≫ (forget observe).map = 𝟙 _ at cancel
  rw [← Category.assoc, cancel, Category.id_comp]

theorem change_forget (other : A ⟶ D) :
    (change observe other).comp (forget other) = forget observe := by
  apply PositiveMap.ext
  change ((forget observe).map ≫ (annotation other).map) ≫ (forget other).map = _
  have cancel := congrArg PositiveMap.map (annotation_forget other)
  change (annotation other).map ≫ (forget other).map = 𝟙 _ at cancel
  rw [Category.assoc, cancel, Category.comp_id]

/-- Uniqueness is conditional on preserving the complete original computation. -/
theorem change_unique (other : A ⟶ D) (h : PositiveMap (positive observe) (positive other))
    (retains : h.comp (forget other) = forget observe) : h = change observe other := by
  apply PositiveMap.ext
  have keep := congrArg PositiveMap.map retains
  change h.map ≫ (forget other).map = (forget observe).map at keep
  have cancel := congrArg PositiveMap.map (forget_annotation other)
  change (forget other).map ≫ (annotation other).map = 𝟙 _ at cancel
  change h.map = (forget observe).map ≫ (annotation other).map
  rw [← keep, Category.assoc, cancel, Category.comp_id]

theorem change_interpret (other : A ⟶ D) :
    (derivation observe).interpret.val ≫ (change observe other).map.f =
      (derivation other).interpret.val := by
  have maps := congrArg (fun h => h.map.f) (annotation_change observe other)
  change (annotation observe).map.f ≫ (change observe other).map.f = (annotation other).map.f at maps
  change ((ReturnAdmission.derivation A).interpret.val ≫ (annotation observe).map.f) ≫ _ = _
  rw [Category.assoc, maps]
  rfl

end MinervaOrder.FutureEvidence.ReturnObservation

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.projection_annotation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.projection_annotation

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.forget_annotation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.forget_annotation

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.annotationIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.annotationIso

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.outgoingEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.outgoingEquiv

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.change

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.change_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.change_pure

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.change_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.change_self

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.change_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.change_comp

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.change_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.change_inverse

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.annotation_change' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.annotation_change

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.change_forget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.change_forget

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.change_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.change_unique

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.change_interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.change_interpret
