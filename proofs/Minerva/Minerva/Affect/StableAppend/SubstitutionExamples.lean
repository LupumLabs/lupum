import Minerva.Affect.StableAppend.Substitution

/-!
The comparison preserves logical dependent payloads through an admitted projection.
The projection forgets a Bool parent field; its free comparison does not invert parents.
-/

namespace Minerva.Affect.StableAppend.SubstitutionExamples

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension

private abbrev base : Fin 2 ⥤ Type := (Functor.const (Fin 2)).obj Unit
private abbrev history : Fin 2 ⥤ Type := (Functor.const (Fin 2)).obj (Fin 3)
private abbrev flags : Fin 2 ⥤ Type := (Functor.const (Fin 2)).obj Bool
private abbrev originalContext := CategoryOfElements.π (FutureEvidence.diagram base) ⋙ history
private abbrev originalParent := NegativeTail.constant (A := base) history
private abbrev flagContext := reindex (totalProjection originalContext)
  (CategoryOfElements.π (FutureEvidence.diagram base) ⋙ flags)
private abbrev sourceContext := negativeComprehension flagContext
private abbrev joint := NegativeFamily.ofTail originalParent (NegativeTail.constant flags)
private abbrev sourceParent := joint.tail
private abbrev projection := joint.projection
private abbrev descriptor : Descriptor originalParent (Fin 3) := NegativeMap.id originalParent

private def element (d : Fin 3) (i : Fin d.val) : Type := Fin (d.val + i.val + 10)
private abbrev vector (d : Fin 3) : Type := Vector (fun a : Fin 3 => a.val) element d
private def payload (d : Fin 3) (high : Bool) : vector d :=
  fun i => ⟨(if high then 8 else 7) + i.val, by split <;> omega⟩

private abbrev originalChild := family descriptor vector
private abbrev directChild := family (projection.comp descriptor) vector
private noncomputable abbrev comparison := freeComparison projection descriptor vector
private noncomputable abbrev directFree := freeFamily (projection.comp descriptor) vector
private noncomputable abbrev pulledFree := projection.positiveFamily (freeFamily descriptor vector)
private noncomputable abbrev originalMotive := monad.free.obj originalChild

private abbrev full : Behavior base (0 : Fin 2) := Behavior.pure ()
private abbrev point (d : Fin 3) (flag : Bool) : (totalFunctor sourceContext).Elements :=
  ⟨0, ⟨full, ⟨d, flag⟩⟩⟩
private abbrev originalPoint (x : (totalFunctor sourceContext).Elements) :=
  (CategoryOfElements.map (totalNatTrans projection.map)).obj x
private abbrev advance : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
private abbrev future : (totalFunctor sourceContext).Elements :=
  ⟨1, (totalFunctor sourceContext).map advance (point 2 false).2⟩
private abbrev shift : point 2 false ⟶ future :=
  CategoryOfElements.homMk _ _ advance rfl
private abbrev originalShift : originalPoint (point 2 false) ⟶ originalPoint future :=
  (CategoryOfElements.map (totalNatTrans projection.map)).map shift

private def directValue (x : (totalFunctor sourceContext).Elements) (high : Bool) :
    directChild.obj x :=
  payload (read (projection.comp descriptor) ⟨x.1, x.2.1⟩ x.2.2) high
private def originalValue (x : (totalFunctor originalContext).Elements) (high : Bool) :
    originalChild.obj x := payload (read descriptor ⟨x.1, x.2.1⟩ x.2.2) high

private theorem payload_cast {a b : Fin 3} (same : a = b) (high : Bool) :
    cast (congrArg vector same) (payload a high) = payload b high := by
  cases same
  rfl

private theorem direct_value_world {x y : (totalFunctor sourceContext).Elements}
    (f : x ⟶ y) (high : Bool) : directChild.map f (directValue x high) = directValue y high := by
  rw [family_map]
  exact payload_cast (read_total (projection.comp descriptor) f) high

private theorem original_value_world {x y : (totalFunctor originalContext).Elements}
    (f : x ⟶ y) (high : Bool) :
    originalChild.map f (originalValue x high) = originalValue y high := by
  rw [family_map]
  exact payload_cast (read_total descriptor f) high

private theorem comparison_value (x : (totalFunctor sourceContext).Elements) (high : Bool) :
    (eqToHom (family_comp projection descriptor vector)).app x (directValue x high) =
      originalValue (originalPoint x) high := rfl

private noncomputable abbrev many : Behavior directChild (point 2 false) :=
  (Behavior.pure (directValue (point 2 false) false)).union
    (Behavior.pure (directValue (point 2 false) true))
private noncomputable abbrev originalMany : Behavior originalChild (originalPoint (point 2 false)) :=
  (Behavior.pure (originalValue (originalPoint (point 2 false)) false)).union
    (Behavior.pure (originalValue (originalPoint (point 2 false)) true))
private noncomputable abbrev forwarded : Behavior originalChild (originalPoint (point 2 false)) :=
  comparison.hom.f.app (point 2 false) many
private noncomputable abbrev backward : Behavior directChild (point 2 false) :=
  comparison.inv.f.app (point 2 false) originalMany

private theorem future_values_differ :
    originalValue (originalPoint future) false ≠ originalValue (originalPoint future) true := by
  intro same
  have values := congrArg (fun v => (v (0 : Fin 2)).val) same
  exact (by decide : (7 : Nat) ≠ 8) values

private theorem direct_future_values_differ : directValue future false ≠ directValue future true := by
  intro same
  have values := congrArg (fun v => (v (0 : Fin 2)).val) same
  exact (by decide : (7 : Nat) ≠ 8) values

open scoped Classical in
private theorem forwarded_future :
    forwarded.app originalShift =
      {originalValue (originalPoint future) false, originalValue (originalPoint future) true} := by
  rw [freeComparison_future]
  change (({directChild.map shift (directValue (point 2 false) false)} ∪
    {directChild.map shift (directValue (point 2 false) true)} : Finset (directChild.obj future))).image
      ((eqToHom (family_comp projection descriptor vector)).app future) = _
  rw [direct_value_world, direct_value_world, Finset.image_union,
    Finset.image_singleton, Finset.image_singleton, comparison_value, comparison_value]
  exact Finset.singleton_union _ _

open scoped Classical in
private theorem backward_future :
    backward.app shift = {directValue future false, directValue future true} := by
  have law := freeComparison_backward projection descriptor vector (point 2 false) originalMany
  have observed := congrArg (fun R => R.app shift) law
  refine observed.trans ?_
  change (({originalChild.map originalShift (originalValue (originalPoint (point 2 false)) false)} ∪
    {originalChild.map originalShift (originalValue (originalPoint (point 2 false)) true)} :
      Finset (originalChild.obj (originalPoint future)))).image
      ((eqToHom (family_comp projection descriptor vector).symm).app future) = _
  rw [original_value_world, original_value_world]
  change (({payload 2 false} ∪ {payload 2 true} : Finset (vector 2)).image id) =
    {payload 2 false, payload 2 true}
  rw [Finset.image_id]
  exact Finset.singleton_union _ _

/-- Distinct source parents project to one parent while actual descriptor dimensions remain. -/
theorem noninjective_projection_retains_dependent_fibres :
    point 2 false ≠ point 2 true ∧
      originalPoint (point 2 false) = originalPoint (point 2 true) ∧
      directChild.obj (point 0 false) = vector 0 ∧
      directChild.obj (point 1 false) = vector 1 ∧
      directChild.obj (point 2 false) = vector 2 ∧
      (∀ v : directChild.obj (point 0 false), v = payload 0 false) ∧
      (directValue (point 2 false) false (0 : Fin 2)).val = 7 ∧
      (directValue (point 2 true) false (1 : Fin 2)).val = 8 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  · intro same
    exact Bool.false_ne_true (congrArg (fun x => x.2.2.2) same)
  · intro v
    exact vector_zero_unique (fun d : Fin 3 => d.val) element 0 rfl v (payload 0 false)

open scoped Classical in
/-- Forward conversion preserves both non-pure outcomes at the genuine future endpoint. -/
theorem forward_nonpure_future_observation :
    (point 2 false).1 ≠ future.1 ∧
      forwarded.app originalShift = (many.app shift).image
        ((eqToHom (family_comp projection descriptor vector)).app future) ∧
      forwarded.app originalShift =
        {originalValue (originalPoint future) false, originalValue (originalPoint future) true} ∧
      (forwarded.app originalShift).card = 2 ∧
      (originalValue (originalPoint future) false (0 : Fin 2)).val = 7 ∧
      (originalValue (originalPoint future) false (1 : Fin 2)).val = 8 ∧
      (originalValue (originalPoint future) true (0 : Fin 2)).val = 8 ∧
      (originalValue (originalPoint future) true (1 : Fin 2)).val = 9 := by
  refine ⟨by decide, freeComparison_future _ _ _ shift many, forwarded_future,
    ?_, rfl, rfl, rfl, rfl⟩
  rw [forwarded_future]
  exact Finset.card_pair future_values_differ

open scoped Classical in
/-- The backward conversion also preserves ordered payloads and both full behavior round trips. -/
theorem backward_nonpure_future_observation :
    backward.app shift = {directValue future false, directValue future true} ∧
      (backward.app shift).card = 2 ∧
      comparison.inv.f.app (point 2 false) forwarded = many ∧
      comparison.hom.f.app (point 2 false) backward = originalMany ∧
      (directValue future false (0 : Fin 2)).val = 7 ∧
      (directValue future false (1 : Fin 2)).val = 8 ∧
      (directValue future true (0 : Fin 2)).val = 8 ∧
      (directValue future true (1 : Fin 2)).val = 9 := by
  refine ⟨backward_future, ?_, freeComparison_left_inverse _ _ _ _ many,
    freeComparison_right_inverse _ _ _ _ originalMany, rfl, rfl, rfl, rfl⟩
  rw [backward_future]
  exact Finset.card_pair direct_future_values_differ

private def emptyIncluded : (Behavior.empty : Behavior base (0 : Fin 2)).Included full :=
  fun _ _ => Finset.empty_subset _
private abbrev strictProfile : Refinement base 0 := ⟨Behavior.empty, full, emptyIncluded⟩
private abbrev signedPoint : (tailContext sourceContext).Elements :=
  ⟨0, ⟨strictProfile, ⟨(2 : Fin 3), false⟩⟩⟩
private abbrev lowPoint := (CategoryOfElements.map (smallerTail sourceContext sourceParent)).obj signedPoint
private abbrev highPoint := (CategoryOfElements.map (largerTail sourceContext)).obj signedPoint
private noncomputable abbrev lowMany : Behavior directChild lowPoint :=
  (Behavior.pure (directValue lowPoint false)).union (Behavior.pure (directValue lowPoint true))

open scoped Classical in
private theorem signed_current :
    (comparison.hom.f.app highPoint (directFree.transport.f.app signedPoint lowMany)).app
        (𝟙 (originalPoint highPoint)) =
      {originalValue (originalPoint highPoint) false, originalValue (originalPoint highPoint) true} := by
  have futureLaw := freeComparison_future projection descriptor vector (𝟙 highPoint)
    (directFree.transport.f.app signedPoint lowMany)
  rw [(CategoryOfElements.map (totalNatTrans projection.map)).map_id] at futureLaw
  have transportLaw := free_future (projection.comp descriptor) vector (𝟙 signedPoint) lowMany
  rw [(CategoryOfElements.map (largerTail sourceContext)).map_id,
    (CategoryOfElements.map (smallerTail sourceContext sourceParent)).map_id] at transportLaw
  change (directFree.transport.f.app signedPoint lowMany).app (𝟙 highPoint) =
    (lowMany.app (𝟙 lowPoint)).image (fun v => v) at transportLaw
  refine futureLaw.trans ((congrArg
    (fun values : Finset (directChild.obj highPoint) => values.image
      ((eqToHom (family_comp projection descriptor vector)).app highPoint)) transportLaw).trans ?_)
  change ((({directChild.map (𝟙 lowPoint) (directValue lowPoint false)} ∪
      {directChild.map (𝟙 lowPoint) (directValue lowPoint true)} : Finset (directChild.obj lowPoint))).image
      (fun v => v)).image ((eqToHom (family_comp projection descriptor vector)).app highPoint) = _
  rw [directChild.map_id_apply, directChild.map_id_apply]
  change (({payload 2 false} ∪ {payload 2 true} : Finset (vector 2)).image id).image id =
    {payload 2 false, payload 2 true}
  rw [Finset.image_id, Finset.image_id]
  exact Finset.singleton_union _ _

open scoped Classical in
/-- Both signed squares act on a two-outcome behavior across a strict empty-profile inclusion. -/
theorem signed_comparison_preserves_nonpure_payload :
    (Behavior.empty : Behavior base (0 : Fin 2)) ≠ full ∧
      pulledFree.transport.f.app signedPoint (comparison.hom.f.app lowPoint lowMany) =
        comparison.hom.f.app highPoint (directFree.transport.f.app signedPoint lowMany) ∧
      directFree.transport.f.app signedPoint
          (comparison.inv.f.app lowPoint (comparison.hom.f.app lowPoint lowMany)) =
        comparison.inv.f.app highPoint
          (pulledFree.transport.f.app signedPoint (comparison.hom.f.app lowPoint lowMany)) ∧
      (comparison.hom.f.app highPoint (directFree.transport.f.app signedPoint lowMany)).app
          (𝟙 (originalPoint highPoint)) =
        {originalValue (originalPoint highPoint) false, originalValue (originalPoint highPoint) true} ∧
      (originalValue (originalPoint highPoint) false (0 : Fin 2)).val = 7 ∧
      (originalValue (originalPoint highPoint) false (1 : Fin 2)).val = 8 := by
  refine ⟨?_, (freeComparisonPositive _ _ _).preserves_apply signedPoint lowMany,
    (freeComparisonInversePositive _ _ _).preserves_apply signedPoint
      (comparison.hom.f.app lowPoint lowMany), signed_current, rfl, rfl⟩
  intro same
  have sets := congrArg (fun R : Behavior base (0 : Fin 2) => R.app (𝟙 (0 : Fin 2))) same
  change (∅ : Finset Unit) = {()} at sets
  have member : () ∈ (∅ : Finset Unit) := sets.symm ▸ Finset.mem_singleton_self ()
  exact Finset.notMem_empty () member

private noncomputable def originalSection : Section originalMotive.A where
  app x := ↾fun _ => (Behavior.pure (originalValue x false)).union
    (Behavior.pure (originalValue x true))
  naturality x y f := by
    classical
    apply ConcreteCategory.hom_ext
    intro _
    apply Behavior.ext
    intro z g
    change {originalChild.map g (originalValue y false)} ∪
      {originalChild.map g (originalValue y true)} =
      {originalChild.map (f ≫ g) (originalValue x false)} ∪
      {originalChild.map (f ≫ g) (originalValue x true)}
    rw [original_value_world, original_value_world, original_value_world, original_value_world]

private noncomputable abbrev originalBody : Body originalMotive :=
  SectionExtension.restrict (unitLift originalContext) originalMotive.A originalSection
private noncomputable abbrev pulledBody := TailSubstitution.body projection originalBody
private noncomputable abbrev directBody := mapBody comparison.inv pulledBody
private noncomputable abbrev directExtension := (freeExtension (projection.comp descriptor) vector).1 directBody
private noncomputable abbrev pulledExtension := (pulledFreeExtension projection descriptor vector).1 pulledBody
private noncomputable abbrev originalExtension := (freeExtension descriptor vector).1 originalBody
private abbrev sourceBodyPoint : (singletonContext sourceContext).Elements :=
  ⟨0, ⟨(), ⟨(2 : Fin 3), false⟩⟩⟩
private abbrev boundaryPoint := (CategoryOfElements.map (unitLift sourceContext)).obj sourceBodyPoint

private theorem mapped_direct_body : mapBody comparison.hom directBody = pulledBody := by
  rw [mapBody_comp, comparison.inv_hom_id, mapBody_id]

private theorem direct_pulled_extension : directExtension ≫ comparison.hom.f = pulledExtension := by
  have law := freeExtension_comparison projection descriptor vector directBody
  rw [mapped_direct_body] at law
  exact law

private theorem pulled_direct_extension : pulledExtension ≫ comparison.inv.f = directExtension :=
  pulledFreeExtension_comparison projection descriptor vector pulledBody

private theorem pulled_boundary_value :
    pulledExtension.app boundaryPoint PUnit.unit = originalMany := by
  have boundary := (pulledFreeExtension projection descriptor vector).2 pulledBody
  exact congrArg (fun s => s.app sourceBodyPoint PUnit.unit) boundary

open scoped Classical in
private theorem original_many_current :
    originalMany.app (𝟙 (originalPoint boundaryPoint)) =
      {originalValue (originalPoint boundaryPoint) false, originalValue (originalPoint boundaryPoint) true} := by
  change {originalChild.map (𝟙 (originalPoint boundaryPoint)) (originalValue _ false)} ∪
    {originalChild.map (𝟙 (originalPoint boundaryPoint)) (originalValue _ true)} = _
  rw [originalChild.map_id_apply, originalChild.map_id_apply]
  exact Finset.singleton_union _ _

open scoped Classical in
/-- An inhabited mapped body gives both extension equations at the actual reindexed algebra. -/
theorem inhabited_extension_comparison :
    directExtension ≫ comparison.hom.f = pulledExtension ∧
      pulledExtension ≫ comparison.inv.f = directExtension ∧
      mapBody comparison.hom directBody = pulledBody ∧
      (comparison.hom.f.app boundaryPoint (directExtension.app boundaryPoint PUnit.unit)).app
          (𝟙 (originalPoint boundaryPoint)) =
        {originalValue (originalPoint boundaryPoint) false, originalValue (originalPoint boundaryPoint) true} ∧
      (originalValue (originalPoint boundaryPoint) false (0 : Fin 2)).val = 7 ∧
      (originalValue (originalPoint boundaryPoint) false (1 : Fin 2)).val = 8 := by
  have value := congrArg (fun s => s.app boundaryPoint PUnit.unit) direct_pulled_extension
  refine ⟨direct_pulled_extension, pulled_direct_extension, mapped_direct_body, ?_, rfl, rfl⟩
  change comparison.hom.f.app boundaryPoint (directExtension.app boundaryPoint PUnit.unit) =
    pulledExtension.app boundaryPoint PUnit.unit at value
  rw [value, pulled_boundary_value]
  exact original_many_current

/-- The original body pulls through the iso without recovering the forgotten Bool field. -/
theorem original_body_projection_comparison :
    directExtension ≫ comparison.hom.f = FutureEvidence.Section.precompose
        (CategoryOfElements.map (totalNatTrans projection.map)) originalExtension ∧
      pulledExtension.app (point 2 false) PUnit.unit =
        originalExtension.app (originalPoint (point 2 false)) PUnit.unit ∧
      pulledExtension.app (point 2 false) PUnit.unit =
        pulledExtension.app (point 2 true) PUnit.unit ∧
      (originalValue (originalPoint (point 2 false)) false (0 : Fin 2)).val = 7 ∧
      (originalValue (originalPoint (point 2 true)) false (1 : Fin 2)).val = 8 := by
  have pull := freeExtension_pull projection descriptor vector originalBody
  change pulledExtension = FutureEvidence.Section.precompose
    (CategoryOfElements.map (totalNatTrans projection.map)) originalExtension at pull
  refine ⟨freeExtension_original_body _ _ _ originalBody, ?_, ?_, rfl, rfl⟩
  · exact congrArg (fun s => s.app (point 2 false) PUnit.unit) pull
  · exact (congrArg (fun s => s.app (point 2 false) PUnit.unit) pull).trans
      (congrArg (fun s => s.app (point 2 true) PUnit.unit) pull).symm

end Minerva.Affect.StableAppend.SubstitutionExamples

/-- info: 'Minerva.Affect.StableAppend.SubstitutionExamples.noninjective_projection_retains_dependent_fibres' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.SubstitutionExamples.noninjective_projection_retains_dependent_fibres

/-- info: 'Minerva.Affect.StableAppend.SubstitutionExamples.forward_nonpure_future_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.SubstitutionExamples.forward_nonpure_future_observation

/-- info: 'Minerva.Affect.StableAppend.SubstitutionExamples.backward_nonpure_future_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.SubstitutionExamples.backward_nonpure_future_observation

/-- info: 'Minerva.Affect.StableAppend.SubstitutionExamples.signed_comparison_preserves_nonpure_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.SubstitutionExamples.signed_comparison_preserves_nonpure_payload

/-- info: 'Minerva.Affect.StableAppend.SubstitutionExamples.inhabited_extension_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.SubstitutionExamples.inhabited_extension_comparison

/-- info: 'Minerva.Affect.StableAppend.SubstitutionExamples.original_body_projection_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.SubstitutionExamples.original_body_projection_comparison
