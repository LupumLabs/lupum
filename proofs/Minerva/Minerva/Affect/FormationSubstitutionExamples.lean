import Minerva.Affect.FormationSubstitution

/-! Uniform value substitution retains dependent witnesses and actual parent indices. -/

namespace Minerva.Affect.Formation.SubstitutionExamples

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension Assignment.TwoWorlds

private abbrev metadata : Tail entries := .constant entries
private abbrev context : Tail entries := .append metadata .assignment
private abbrev forgetMetadata : Substitution context .assignment := .snd _ _
private abbrev recordValue : Value (A := entries) .assignment := .record entries
private abbrev contextPoint : (totalFunctor context.context).Elements :=
  ⟨0, ⟨both, ⟨false, lengths⟩⟩⟩
private abbrev weakenedRecord : Value context := Value.substitute forgetMetadata recordValue
private def weakenedFilled (a : Bool) : weakenedRecord.interpret.obj contextPoint :=
  (Assignment.fill entries entry).app point (witness a)

/-- Constants and members weaken uniformly; identity retains the original code. -/
theorem constant_member_and_identity :
    Value.substitute forgetMetadata (.constant .assignment entries) =
      .constant context entries ∧
    Value.substitute forgetMetadata (.member .assignment) = .member context ∧
    Value.substitute (.id .assignment) recordValue = recordValue ∧
    (Value.substitute forgetMetadata (.constant .assignment entries)).interpret.obj
      contextPoint = Bool := ⟨rfl, rfl, rfl, rfl⟩

private abbrev weakenedMember : Value context :=
  Value.substitute forgetMetadata (.member .assignment)
private def retainedMember (a : Bool) : weakenedMember.interpret.obj contextPoint := witness a
private abbrev contextFuture : (totalFunctor context.context).Elements :=
  ⟨1, (totalFunctor context.context).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    contextPoint.2⟩
private abbrev contextShift : contextPoint ⟶ contextFuture :=
  CategoryOfElements.homMk _ _ (homOfLE (by decide)) rfl

/-- Actual members and constant payloads survive weakening and genuine world movement. -/
theorem weakened_member_and_constant_world :
    contextPoint.1 ≠ contextFuture.1 ∧
    (retainedMember false).val = false ∧ (retainedMember true).val = true ∧
    (weakenedMember.interpret.map contextShift (retainedMember false)).val = false ∧
    (weakenedMember.interpret.map contextShift (retainedMember true)).val = true ∧
    (Value.substitute forgetMetadata (.constant .assignment entries)).interpret.map
      contextShift true = true := ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩

/-- Record substitution retains the chosen witness and its own payload dimension. -/
theorem weakened_record_dimensions :
    weakenedRecord = .subst forgetMetadata recordValue ∧
    (weakenedFilled false).1.val = false ∧ (weakenedFilled true).1.val = true ∧
    Assignment.lookup contextPoint.2.2.2 (weakenedFilled false).1 = 1 ∧
    Assignment.lookup contextPoint.2.2.2 (weakenedFilled true).1 = 2 ∧
    weakenedFilled false ≠ weakenedFilled true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro same
  exact Bool.false_ne_true (congrArg (fun r => r.1.val) same)

private abbrev selectedValue : Value (A := entries) .selection :=
  Value.substitute .selected recordValue
private abbrev boundValue : Value (A := entries) .selection :=
  Value.substitute .bound recordValue
private abbrev zeroPoint : (totalFunctor (Tail.selection (A := entries)).context).Elements :=
  ⟨0, ⟨both, ⟨lengths, Assignment.Selection.zero lengths⟩⟩⟩
private abbrev selectedPoint : (totalFunctor (Tail.assignment (A := entries)).context).Elements :=
  (CategoryOfElements.map (totalNatTrans
    (Substitution.selected (A := entries)).interpret.map)).obj zeroPoint
private abbrev boundPoint : (totalFunctor (Tail.assignment (A := entries)).context).Elements :=
  (CategoryOfElements.map (totalNatTrans
    (Substitution.bound (A := entries)).interpret.map)).obj zeroPoint
private def selectedRecord (a : Bool) : selectedValue.interpret.obj zeroPoint :=
  (Assignment.fill entries entry).app selectedPoint (witness a)
private def boundRecord (a : Bool) : boundValue.interpret.obj zeroPoint :=
  (Assignment.fill entries entry).app boundPoint (witness a)

/-- Selected zero lengths do not erase the retained bound or identify witnesses. -/
theorem selected_and_bound_records :
    Assignment.lookup selectedPoint.2.2 (selectedRecord false).1 = 0 ∧
    Assignment.lookup selectedPoint.2.2 (selectedRecord true).1 = 0 ∧
    Assignment.lookup boundPoint.2.2 (boundRecord false).1 = 1 ∧
    Assignment.lookup boundPoint.2.2 (boundRecord true).1 = 2 ∧
    (selectedRecord false).1.val = false ∧ (selectedRecord true).1.val = true ∧
    selectedRecord false ≠ selectedRecord true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro same
  exact Bool.false_ne_true (congrArg (fun r => r.1.val) same)

private def stoppedView : RecordControl.Readout entries where
  app _ := ↾fun _ => ⟨none⟩
  naturality _ _ _ := rfl
private def stoppedControl : RecordControl.Control stoppedView both :=
  ⟨Assignment.Selection.zero _, Assignment.Selection.zero _⟩
private abbrev stoppedContext : Tail entries := .append metadata (.controlled stoppedView)
private abbrev forgetStoppedMetadata :
    Substitution stoppedContext (.controlled stoppedView) := .snd _ _
private abbrev stoppedOriginal : (totalFunctor (Tail.controlled stoppedView).context).Elements :=
  ⟨0, ⟨both, stoppedControl⟩⟩
private abbrev stoppedPoint : (totalFunctor stoppedContext.context).Elements :=
  ⟨0, ⟨both, ⟨false, stoppedControl⟩⟩⟩
private abbrev stoppedCode : Value stoppedContext :=
  Value.substitute forgetStoppedMetadata (.controlledRecord stoppedView)
private def stoppedRecord (a : Bool) : stoppedCode.interpret.obj stoppedPoint :=
  RecordControl.stoppedRecord stoppedView stoppedOriginal ⟨a, mem_carrier a⟩ rfl

/-- Controlled stop remains a dependent record with the actual chosen witness. -/
theorem controlled_stop_witnesses :
    stoppedCode = .subst forgetStoppedMetadata (.controlledRecord stoppedView) ∧
    (stoppedRecord false).1.val = false ∧ (stoppedRecord true).1.val = true ∧
    Assignment.lookup (RecordControl.lengths stoppedView stoppedControl)
      (stoppedRecord false).1 = 0 ∧
    Assignment.lookup (RecordControl.lengths stoppedView stoppedControl)
      (stoppedRecord true).1 = 0 ∧
    stoppedRecord false ≠ stoppedRecord true := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact RecordControl.stop_length stoppedView stoppedControl (stoppedRecord false).1 rfl
  · exact RecordControl.stop_length stoppedView stoppedControl (stoppedRecord true).1 rfl
  · intro same
    exact Bool.false_ne_true (congrArg (fun r => r.1.val) same)

private abbrev reordered : Tail entries := .append .assignment metadata
private abbrev reorder : Substitution reordered context :=
  (Substitution.snd _ _).pair (.fst _ _)

/-- Adjacent residual substitution composes the admitted maps without erasing a record. -/
theorem adjacent_record_substitution :
    Value.substitute reorder (.subst forgetMetadata recordValue) =
      .subst (reorder.comp forgetMetadata) recordValue ∧
    ((reorder.comp forgetMetadata).interpret.map =
      (Substitution.fst (A := entries) .assignment metadata).interpret.map) :=
  ⟨rfl, Substitution.pair_snd _ _⟩

private abbrev descriptors : Fin 2 ⥤ Type := (Functor.const (Fin 2)).obj (Fin 3)
private abbrev descriptorTail : Tail entries := .constant descriptors
private abbrev flagTail : Tail entries := .constant ((Functor.const (Fin 2)).obj Bool)
private abbrev flaggedTail : Tail entries := .append descriptorTail flagTail
private abbrev forgetFlag : Substitution flaggedTail descriptorTail := .fst _ _
private abbrev child (d : Fin 3) : Type := Fin d.val
private abbrev stableValue : Value descriptorTail := .stable (.id descriptorTail) child
private abbrev stablePulled : Value flaggedTail := Value.substitute forgetFlag stableValue
private abbrev flaggedPoint (d : Fin 3) (flag : Bool) :
    (totalFunctor flaggedTail.context).Elements := ⟨0, ⟨both, ⟨d, flag⟩⟩⟩

/-- Stable normalization composes the descriptor and retains zero, one and two fibers. -/
theorem stable_descriptor_fibres :
    stablePulled = .stable (forgetFlag.comp (.id descriptorTail)) child ∧
    stablePulled.interpret.obj (flaggedPoint 0 false) = Fin 0 ∧
    stablePulled.interpret.obj (flaggedPoint 1 false) = Fin 1 ∧
    stablePulled.interpret.obj (flaggedPoint 2 false) = Fin 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

private def trueProfile : Behavior entries 0 where
  app _ := {true}
  transport := by intro _ _ _ _ _ member; exact member
private def trueIncluded : trueProfile.Included both := fun _ _ a _ => mem_carrier a
private abbrev strictRefinement : Refinement entries 0 := ⟨trueProfile, both, trueIncluded⟩
private abbrev restrictionPoint : (tailContext context.context).Elements :=
  ⟨0, ⟨strictRefinement, contextPoint.2.2⟩⟩
private abbrev restrictedPoint : (totalFunctor context.context).Elements :=
  (CategoryOfElements.map (smallerTail context.context context.negative)).obj restrictionPoint
private def restrictedRecord : weakenedRecord.interpret.obj restrictedPoint :=
  ⟨⟨true, by
    change true ∈ ({true} : Finset Bool)
    exact Finset.mem_singleton_self _⟩,
    fun i => if i.val = 0 then false else true⟩
private def liftedRecord : weakenedRecord.interpret.obj contextPoint :=
  weakenedRecord.family.transport.app restrictionPoint restrictedRecord

private abbrev stopRestrictionPoint : (tailContext stoppedContext.context).Elements :=
  ⟨0, ⟨strictRefinement, stoppedPoint.2.2⟩⟩
private abbrev stopRestrictedPoint : (totalFunctor stoppedContext.context).Elements :=
  (CategoryOfElements.map (smallerTail stoppedContext.context stoppedContext.negative)).obj
    stopRestrictionPoint
private def restrictedStop : stoppedCode.interpret.obj stopRestrictedPoint :=
  RecordControl.stoppedRecord stoppedView
    ((CategoryOfElements.map (totalNatTrans forgetStoppedMetadata.interpret.map)).obj stopRestrictedPoint)
    ⟨true, by
      change true ∈ ({true} : Finset Bool)
      exact Finset.mem_singleton_self _⟩ rfl
private def liftedStop : stoppedCode.interpret.obj stoppedPoint :=
  stoppedCode.family.transport.app stopRestrictionPoint restrictedStop

/-- Signed transport includes the actual witness and retains both ordered coordinates. -/
theorem strict_record_transport :
    trueProfile ≠ both ∧
    restrictedRecord.1.val = true ∧ liftedRecord.1.val = true ∧
    liftedRecord.2 (0 : Fin 2) = false ∧ liftedRecord.2 (1 : Fin 2) = true ∧
    restrictedStop.1.val = true ∧ liftedStop.1.val = true ∧
    Assignment.lookup (RecordControl.lengths stoppedView stoppedControl) liftedStop.1 = 0 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · intro same
    have sets : ({true} : Finset Bool) = carrier :=
      congrArg (fun R : Behavior entries 0 => R.app (𝟙 (0 : Fin 2))) same
    have impossible : false ∈ ({true} : Finset Bool) := by
      rw [sets]
      exact mem_carrier false
    exact (by decide : false ∉ ({true} : Finset Bool)) impossible
  · exact RecordControl.stop_length stoppedView stoppedControl liftedStop.1 rfl

private abbrev sourcePoint := flaggedPoint 2 false
private abbrev originalPoint (x : (totalFunctor flaggedTail.context).Elements) :=
  (CategoryOfElements.map (totalNatTrans forgetFlag.interpret.map)).obj x
private abbrev advanceWorld : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
private abbrev future : (totalFunctor flaggedTail.context).Elements :=
  ⟨1, (totalFunctor flaggedTail.context).map advanceWorld sourcePoint.2⟩
private abbrev shift : sourcePoint ⟶ future := CategoryOfElements.homMk _ _ advanceWorld rfl
private abbrev originalShift : originalPoint sourcePoint ⟶ originalPoint future :=
  (CategoryOfElements.map (totalNatTrans forgetFlag.interpret.map)).map shift
private abbrev firstChild : stablePulled.interpret.obj sourcePoint := (0 : Fin 2)
private abbrev secondChild : stablePulled.interpret.obj sourcePoint := (1 : Fin 2)
private noncomputable abbrev comparison := Value.freeComparison forgetFlag stableValue
private noncomputable abbrev many : Behavior stablePulled.interpret sourcePoint :=
  (Behavior.pure firstChild).union (Behavior.pure secondChild)
private noncomputable abbrev originalMany : Behavior stableValue.interpret (originalPoint sourcePoint) :=
  (Behavior.pure (0 : Fin 2)).union (Behavior.pure (1 : Fin 2))
private noncomputable abbrev forwarded := comparison.hom.f.app sourcePoint many
private noncomputable abbrev backward := comparison.inv.f.app sourcePoint originalMany
private noncomputable abbrev nested : Behavior (monad.free.obj stablePulled.interpret).A sourcePoint :=
  (Behavior.pure many).union (Behavior.pure (Behavior.pure secondChild))
private noncomputable abbrev nestedForwarded := nested.map comparison.hom.f

private theorem pair_image {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (a b : X) (c d : Y) (first : f a = c) (second : f b = d) :
    ({a} ∪ {b} : Finset X).image f = {c, d} := by
  rw [Finset.image_union, Finset.image_singleton, Finset.image_singleton, first, second]
  exact Finset.singleton_union _ _

open scoped Classical in
private theorem forwarded_future : forwarded.app originalShift = {(0 : Fin 2), (1 : Fin 2)} := by
  have law := Value.freeComparison_future forgetFlag stableValue shift many
  refine law.trans ?_
  change (({stablePulled.interpret.map shift firstChild} ∪
    {stablePulled.interpret.map shift secondChild} : Finset (stablePulled.interpret.obj future)).image
      ((eqToHom (Value.substitute_interpret forgetFlag stableValue)).app future)) = _
  have first : stablePulled.interpret.map shift firstChild = (0 : Fin 2) := by
    exact (StableAppend.family_map (forgetFlag.comp (.id descriptorTail)).interpret child
      shift firstChild).trans rfl
  have second : stablePulled.interpret.map shift secondChild = (1 : Fin 2) := by
    exact (StableAppend.family_map (forgetFlag.comp (.id descriptorTail)).interpret child
      shift secondChild).trans rfl
  rw [first, second]
  exact pair_image _ _ _ _ _ rfl rfl

open scoped Classical in
private theorem backward_future : backward.app shift = {(0 : Fin 2), (1 : Fin 2)} := by
  have observed := congrArg (fun behavior => behavior.app shift)
    (Value.freeComparison_backward forgetFlag stableValue sourcePoint originalMany)
  refine observed.trans ?_
  change (({stableValue.interpret.map originalShift (0 : Fin 2)} ∪
    {stableValue.interpret.map originalShift (1 : Fin 2)} :
      Finset (stableValue.interpret.obj (originalPoint future))).image
        ((eqToHom (Value.substitute_interpret forgetFlag stableValue).symm).app future)) = _
  have first : stableValue.interpret.map originalShift (0 : Fin 2) = (0 : Fin 2) := by
    exact (StableAppend.family_map (Substitution.id descriptorTail).interpret child
      originalShift (0 : Fin 2)).trans rfl
  have second : stableValue.interpret.map originalShift (1 : Fin 2) = (1 : Fin 2) := by
    exact (StableAppend.family_map (Substitution.id descriptorTail).interpret child
      originalShift (1 : Fin 2)).trans rfl
  rw [first, second]
  exact pair_image _ _ _ _ _ rfl rfl

open scoped Classical in
/-- Forgetting a flag preserves both outcomes across a real world arrow and full action. -/
theorem noninjective_free_value_comparison :
    flaggedPoint 2 false ≠ flaggedPoint 2 true ∧
    originalPoint (flaggedPoint 2 false) = originalPoint (flaggedPoint 2 true) ∧
    sourcePoint.1 ≠ future.1 ∧
    forwarded.app originalShift = {(0 : Fin 2), (1 : Fin 2)} ∧
    (forwarded.app originalShift).card = 2 ∧
    backward.app shift = {(0 : Fin 2), (1 : Fin 2)} ∧
    comparison.inv.f.app sourcePoint forwarded = many ∧
    comparison.hom.f.app sourcePoint backward = originalMany ∧
    comparison.hom.f.app sourcePoint nested.join =
      ((Algebra.reindex (totalNatTrans forgetFlag.interpret.map)).obj
        (monad.free.obj stableValue.interpret)).a.app sourcePoint
          (nested.map comparison.hom.f) ∧
    comparison.inv.f.app sourcePoint
        ((Computation.subst forgetFlag (.free stableValue)).interpret.a.app sourcePoint
          nestedForwarded) =
      (nestedForwarded.map comparison.inv.f).join := by
  refine ⟨?_, rfl, by decide, forwarded_future, ?_, backward_future,
    Value.freeComparison_left_inverse _ _ _ many,
    Value.freeComparison_right_inverse _ _ _ originalMany,
    Value.freeComparison_action forgetFlag stableValue sourcePoint nested,
    Value.freeComparison_inverse_action forgetFlag stableValue sourcePoint nestedForwarded⟩
  · intro same
    exact Bool.false_ne_true (congrArg (fun x => x.2.2.2) same)
  · rw [forwarded_future]
    exact Finset.card_pair (by
      intro same
      have impossible : (0 : Nat) = 1 := congrArg Fin.val same
      omega)

private abbrev reorderedPoint : (totalFunctor reordered.context).Elements :=
  ⟨0, ⟨both, ⟨lengths, false⟩⟩⟩
private abbrev twiceRecord : Value reordered :=
  (recordValue.substitute forgetMetadata).substitute reorder
private abbrev onceRecord : Value reordered := recordValue.substitute (reorder.comp forgetMetadata)
private def composedValue : twiceRecord.interpret.obj reorderedPoint :=
  ⟨witness true, fun i => if i.val = 0 then false else true⟩
private def comparedRecord : onceRecord.interpret.obj reorderedPoint :=
  (Value.substituteComposition reorder forgetMetadata recordValue).map.app reorderedPoint composedValue

private theorem comparedRecord_eq : comparedRecord = composedValue := by
  unfold comparedRecord
  rw [Value.substituteComposition_map]
  rfl

/-- Signed composition retains the selected witness, ordered payload and whole value. -/
theorem signed_smart_composition_keeps_payload :
    comparedRecord.1.val = true ∧
    List.ofFn comparedRecord.2 = [false, true] ∧
    (Value.substituteCompositionInverse reorder forgetMetadata recordValue).map.app
      reorderedPoint comparedRecord = composedValue := by
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun r => r.1.val) comparedRecord_eq
  · exact (congrArg (fun r => List.ofFn r.2) comparedRecord_eq).trans
      (by
        change List.ofFn (fun i : Fin 2 => if i.val = 0 then false else true) = [false, true]
        decide)
  · exact congrArg (fun k => k.map.app reorderedPoint composedValue)
      (Value.substituteComposition_left_inverse reorder forgetMetadata recordValue)

private abbrev originalRecords : Computation (A := entries) .assignment := .free recordValue
private abbrev formedRecords : Computation context := .free weakenedRecord
private noncomputable abbrev recordComparison := Value.freeComparison forgetMetadata recordValue
private noncomputable def recordBody : Body originalRecords.interpret :=
  Assignment.fillBody entries entry
private noncomputable abbrev formedBody : Body formedRecords.interpret :=
  mapBody recordComparison.inv (TailSubstitution.body forgetMetadata.interpret recordBody)

open scoped Classical in
/-- An inhabited record body extends through the explicit comparison at its original boundary. -/
theorem record_extension_uses_mapped_body :
    recordComparison.hom.f.app contextPoint
        ((formedRecords.extension.1 formedBody).app contextPoint PUnit.unit) =
      (originalRecords.extension.1 recordBody).app point PUnit.unit ∧
    ((originalRecords.extension.1 recordBody).app point PUnit.unit).app (𝟙 point) =
      (both.app (𝟙 (0 : Fin 2))).attach.image ((Assignment.fill entries entry).app point) ∧
    filled false ∈ ((originalRecords.extension.1 recordBody).app point PUnit.unit).app (𝟙 point) ∧
    filled true ∈ ((originalRecords.extension.1 recordBody).app point PUnit.unit).app (𝟙 point) ∧
    (filled false).2 (0 : Fin 1) = true ∧ (filled true).2 (1 : Fin 2) = true := by
  refine ⟨?_, Assignment.fill_extend_future entries entry (𝟙 point), ?_, ?_, rfl, rfl⟩
  · have law := Value.freeExtension_original_body forgetMetadata recordValue recordBody
    exact congrArg (fun output => output.app contextPoint PUnit.unit) law
  · exact (Assignment.mem_fill_extend_iff entries entry (𝟙 point) (filled false)).mpr
      ⟨witness false, rfl⟩
  · exact (Assignment.mem_fill_extend_iff entries entry (𝟙 point) (filled true)).mpr
      ⟨witness true, rfl⟩

end Minerva.Affect.Formation.SubstitutionExamples

/-- info: 'Minerva.Affect.Formation.SubstitutionExamples.constant_member_and_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.SubstitutionExamples.constant_member_and_identity

/-- info: 'Minerva.Affect.Formation.SubstitutionExamples.weakened_member_and_constant_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.SubstitutionExamples.weakened_member_and_constant_world

/-- info: 'Minerva.Affect.Formation.SubstitutionExamples.weakened_record_dimensions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.SubstitutionExamples.weakened_record_dimensions

/-- info: 'Minerva.Affect.Formation.SubstitutionExamples.selected_and_bound_records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.SubstitutionExamples.selected_and_bound_records

/-- info: 'Minerva.Affect.Formation.SubstitutionExamples.controlled_stop_witnesses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.SubstitutionExamples.controlled_stop_witnesses

/-- info: 'Minerva.Affect.Formation.SubstitutionExamples.adjacent_record_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.SubstitutionExamples.adjacent_record_substitution

/-- info: 'Minerva.Affect.Formation.SubstitutionExamples.stable_descriptor_fibres' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.SubstitutionExamples.stable_descriptor_fibres

/-- info: 'Minerva.Affect.Formation.SubstitutionExamples.noninjective_free_value_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.SubstitutionExamples.noninjective_free_value_comparison

/-- info: 'Minerva.Affect.Formation.SubstitutionExamples.record_extension_uses_mapped_body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.SubstitutionExamples.record_extension_uses_mapped_body

/-- info: 'Minerva.Affect.Formation.SubstitutionExamples.strict_record_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.SubstitutionExamples.strict_record_transport

/-- info: 'Minerva.Affect.Formation.SubstitutionExamples.signed_smart_composition_keeps_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.SubstitutionExamples.signed_smart_composition_keeps_payload
