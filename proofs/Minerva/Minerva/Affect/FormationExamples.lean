import Minerva.Affect.Formation

/-! Formation retains witness-dependent payloads through weakening and reordering. -/

namespace Minerva.Affect.Formation.Examples

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension Assignment.TwoWorlds

private def records : Computation (A := entries) .assignment := .free (.record entries)

private abbrev metadata : Tail entries := .constant entries
private abbrev context : Tail entries := .append metadata .assignment
private def selectLengths : Substitution context .assignment := .snd _ _
private def weakened : Computation context := .subst selectLengths records

private def extendedPoint : (totalFunctor context.context).Elements :=
  ⟨0, ⟨both, ⟨false, lengths⟩⟩⟩

private noncomputable def recordBody : Body records.interpret := Assignment.fillBody entries entry

theorem weakened_extension :
    (weakened.extension.1 (TailSubstitution.body selectLengths.interpret recordBody)).app
        extendedPoint PUnit.unit =
      (records.extension.1 recordBody).app point PUnit.unit := by
  have law := TailSubstitution.extend_pull selectLengths.interpret records.family recordBody
  exact congrArg (fun s => s.app extendedPoint PUnit.unit) law

open scoped Classical in
theorem weakened_current_records :
    ((weakened.extension.1 (TailSubstitution.body selectLengths.interpret recordBody)).app
        extendedPoint PUnit.unit).app (𝟙 point) =
      (both.app (𝟙 (0 : Fin 2))).attach.image ((Assignment.fill entries entry).app point) := by
  rw [weakened_extension]
  exact Assignment.fill_extend_future entries entry (𝟙 point)

theorem distinct_witness_lengths :
    Assignment.lookup lengths (witness false) = 1 ∧
      Assignment.lookup lengths (witness true) = 2 ∧
      filled false ≠ filled true :=
  ⟨rfl, rfl, filled_ne⟩

private abbrev reorderedContext : Tail entries := .append .assignment metadata
private def reorder : Substitution reorderedContext context :=
  (Substitution.snd _ _).pair (.fst _ _)

theorem reordered_extension :
    (Computation.subst reorder weakened).extension.1
        (TailSubstitution.body reorder.interpret
          (TailSubstitution.body selectLengths.interpret recordBody)) ≫
        ((Algebra.reindexComposition (totalNatTrans reorder.interpret.map)
          (totalNatTrans selectLengths.interpret.map)).inv.app records.interpret).f =
      (Computation.subst (reorder.comp selectLengths) records).extension.1
        (TailSubstitution.body (reorder.comp selectLengths).interpret recordBody) :=
  Computation.substitution_composition reorder selectLengths records recordBody

theorem reorder_preserves_assignment :
    (reorder.comp selectLengths).interpret.map =
      (Substitution.fst (A := entries) .assignment metadata).interpret.map :=
  Substitution.pair_snd _ _

private def stoppedView : RecordControl.Readout entries where
  app _ := ↾fun _ => ⟨none⟩
  naturality _ _ _ := rfl

private def stoppedControl : RecordControl.Control stoppedView both :=
  ⟨Assignment.Selection.zero _, Assignment.Selection.zero _⟩

private def stoppedPoint :
    (totalFunctor (Tail.controlled stoppedView).context).Elements :=
  ⟨0, ⟨both, stoppedControl⟩⟩

private def stopped (a : Bool) : (Value.controlledRecord stoppedView).interpret.obj stoppedPoint :=
  RecordControl.stoppedRecord stoppedView stoppedPoint ⟨a, mem_carrier a⟩ rfl

theorem stopped_retains_distinct_witnesses :
    (stopped false).1.val = false ∧ (stopped true).1.val = true ∧
      stopped false ≠ stopped true := by
  refine ⟨rfl, rfl, ?_⟩
  intro same
  exact Bool.false_ne_true (congrArg (fun r => r.1.val) same)

theorem stopped_payload_length (a : Bool) :
    Assignment.lookup (RecordControl.lengths stoppedView stoppedControl) (stopped a).1 = 0 :=
  RecordControl.stop_length stoppedView stoppedControl (stopped a).1 rfl

private def selectedRecords : Computation (A := entries) .selection :=
  .subst .selected records

private def selectionPoint : (totalFunctor (Tail.selection (A := entries)).context).Elements :=
  ⟨0, ⟨both, ⟨lengths, Assignment.Selection.diagonal lengths⟩⟩⟩

theorem selected_extension :
    (selectedRecords.extension.1
        (TailSubstitution.body (Substitution.selected (A := entries)).interpret recordBody)).app
        selectionPoint PUnit.unit = (records.extension.1 recordBody).app point PUnit.unit := by
  have law := TailSubstitution.extend_pull (Substitution.selected (A := entries)).interpret
    records.family recordBody
  exact congrArg (fun s => s.app selectionPoint PUnit.unit) law

theorem selection_respects_preceding_field (a : Bool) :
    Assignment.lookup selectionPoint.2.2.2.values (witness a) ≤
      Assignment.lookup selectionPoint.2.2.1 (witness a) :=
  Substitution.selected_le_bound ⟨0, both⟩ selectionPoint.2.2 (witness a)

private def zeroPoint : (totalFunctor (Tail.selection (A := entries)).context).Elements :=
  ⟨0, ⟨both, ⟨lengths, Assignment.Selection.zero lengths⟩⟩⟩

private def zeroResultPoint : (totalFunctor (Tail.assignment (A := entries)).context).Elements :=
  (CategoryOfElements.map (totalNatTrans
    (Substitution.selected (A := entries)).interpret.map)).obj zeroPoint

theorem zero_selection_retains_bound (a : Bool) :
    Assignment.lookup zeroPoint.2.2.1 (witness a) = size a ∧
      Assignment.lookup zeroResultPoint.2.2 (witness a) = 0 := ⟨rfl, rfl⟩

open scoped Classical in
theorem zero_selected_current_records :
    ((selectedRecords.extension.1
        (TailSubstitution.body (Substitution.selected (A := entries)).interpret recordBody)).app
        zeroPoint PUnit.unit).app (𝟙 zeroResultPoint) =
      (both.app (𝟙 (0 : Fin 2))).attach.image
        ((Assignment.fill entries entry).app zeroResultPoint) := by
  have law := TailSubstitution.extend_pull (Substitution.selected (A := entries)).interpret
    records.family recordBody
  rw [show (selectedRecords.extension.1
      (TailSubstitution.body (Substitution.selected (A := entries)).interpret recordBody)).app
      zeroPoint PUnit.unit = (records.extension.1 recordBody).app zeroResultPoint PUnit.unit
    from congrArg (fun s => s.app zeroPoint PUnit.unit) law]
  exact Assignment.fill_extend_future entries entry (𝟙 zeroResultPoint)

theorem oversized_selection_rejected :
    ¬∃ s : Assignment.Selection lengths, Assignment.lookup s.values (witness false) = 2 := by
  rintro ⟨s, oversized⟩
  have bounded := s.bounded (𝟙 (0 : Fin 2)) false (mem_carrier false)
  change Assignment.lookup s.values (witness false) ≤ 1 at bounded
  rw [oversized] at bounded
  exact (by decide : ¬(2 ≤ 1)) bounded

example : True := by
  fail_if_success
    have wrongContext : Value (A := entries) metadata := .record entries
  fail_if_success
    have wrongLength : (Value.record (A := entries) entries).interpret.obj point :=
      ⟨witness true, (fun _ : Fin 1 => true)⟩
  trivial

private abbrev history : Fin 2 ⥤ Type := (Functor.const (Fin 2)).obj (Fin 3)
private abbrev historicalMetadata : Tail entries := .constant history
private abbrev historicalContext : Tail entries := .append historicalMetadata .assignment
private abbrev historicalDescriptor : Substitution historicalContext historicalMetadata := .fst _ _

private def historicalElement (d : Fin 3) (i : Fin d.val) : Type := Fin (d.val + i.val + 8)
private abbrev historicalVector (d : Fin 3) : Type :=
  StableAppend.Vector (fun a : Fin 3 => a.val) historicalElement d
private def historicalPayload (d : Fin 3) : historicalVector d :=
  fun i => ⟨7 + i.val, by omega⟩

private abbrev stableVector : Value historicalContext :=
  .stable historicalDescriptor historicalVector

private abbrev historicalPoint (d : Fin 3) (live : Assignment both) :
    (totalFunctor historicalContext.context).Elements := ⟨0, ⟨both, ⟨d, live⟩⟩⟩

private def oneAssignment : Assignment both where
  app _ _ _ := 1
  coherent _ _ _ _ := rfl

private def zeroAssignment : Assignment both where
  app _ _ _ := 0
  coherent _ _ _ _ := rfl

private def falseOnly : Behavior entries 0 where
  app _ := {false}
  transport := by
    intro d e f g a member
    exact member

private def falseIncluded : falseOnly.Included both := fun _ _ a _ => mem_carrier a
private def emptyIncluded : (Behavior.empty : Behavior entries (0 : Fin 2)).Included both :=
  fun _ _ => Finset.empty_subset _
private abbrev strictProfile : Refinement entries 0 := ⟨falseOnly, both, falseIncluded⟩
private abbrev emptyProfile : Refinement entries 0 := ⟨Behavior.empty, both, emptyIncluded⟩

private abbrev historicalUpper : (FutureEvidence.diagram entries).Elements := ⟨0, both⟩
private abbrev historicalLower : (FutureEvidence.diagram entries).Elements := ⟨0, falseOnly⟩
private abbrev historicalEmpty : (FutureEvidence.diagram entries).Elements := ⟨0, Behavior.empty⟩
private abbrev historicalParent (live : Assignment both) :
    historicalContext.context.obj historicalUpper := ⟨(2 : Fin 3), live⟩
private abbrev historicalRestrictedParent (live : Assignment both) :
    historicalContext.context.obj historicalLower :=
  historicalContext.negative.restriction.app ⟨0, strictProfile⟩ (historicalParent live)
private abbrev historicalRestrictedPoint : (totalFunctor historicalContext.context).Elements :=
  ⟨0, ⟨falseOnly, historicalRestrictedParent lengths⟩⟩
private abbrev historicalTailPoint : (tailContext historicalContext.context).Elements :=
  ⟨0, ⟨strictProfile, historicalParent lengths⟩⟩
private def historicalRestrictedVector : stableVector.interpret.obj historicalRestrictedPoint :=
  (StableAppend.negativeFamily historicalDescriptor.interpret historicalVector).restrictArgument
    ⟨0, strictProfile⟩ (historicalParent lengths) (historicalPayload 2)

private theorem live_fields_merge :
    Assignment.restrict falseIncluded lengths = Assignment.restrict falseIncluded oneAssignment := by
  apply Assignment.ext
  intro d f a member
  change a ∈ ({false} : Finset Bool) at member
  have same : a = false := Finset.mem_singleton.mp member
  subst a
  rfl

private theorem empty_live_fields_merge :
    Assignment.restrict emptyIncluded lengths = Assignment.restrict emptyIncluded zeroAssignment := by
  apply Assignment.ext
  intro d f a member
  exact False.elim (Finset.notMem_empty a member)

private theorem live_fields_differ : lengths ≠ oneAssignment := by
  intro same
  have read := congrArg (fun a => Assignment.lookup a (witness true)) same
  exact (by decide : (2 : Nat) ≠ 1) read

private theorem false_profile_strict : falseOnly ≠ both := by
  intro same
  have sets : ({false} : Finset Bool) = carrier :=
    congrArg (fun R : Behavior entries 0 => R.app (𝟙 (0 : Fin 2))) same
  have impossible : true ∈ ({false} : Finset Bool) := by
    rw [sets]
    exact mem_carrier true
  exact (by decide : true ∉ ({false} : Finset Bool)) impossible

/-- Formation selects the actual parent's historical descriptor, including the empty fiber. -/
theorem stable_code_historical_fibres :
    stableVector.interpret.obj (historicalPoint 0 lengths) = historicalVector 0 ∧
      stableVector.interpret.obj (historicalPoint 1 lengths) = historicalVector 1 ∧
      stableVector.interpret.obj (historicalPoint 2 lengths) = historicalVector 2 ∧
      (∀ v : stableVector.interpret.obj (historicalPoint 0 lengths),
        v = historicalPayload 0) ∧
      (historicalPayload 1 (0 : Fin 1)).val = 7 ∧
      (historicalPayload 2 (0 : Fin 2)).val = 7 ∧
      (historicalPayload 2 (1 : Fin 2)).val = 8 := by
  refine ⟨Value.stable_fibre _ _ _, Value.stable_fibre _ _ _, Value.stable_fibre _ _ _,
    ?_, rfl, rfl, rfl⟩
  intro v
  exact StableAppend.vector_zero_unique (fun d : Fin 3 => d.val) historicalElement 0 rfl v
    (historicalPayload 0)

/-- Live fields merge under strict restriction while descriptor and ordered coordinates remain. -/
theorem stable_code_strict_restriction :
    falseOnly ≠ both ∧ lengths ≠ oneAssignment ∧
      historicalRestrictedParent lengths = historicalRestrictedParent oneAssignment ∧
      StableAppend.read historicalDescriptor.interpret historicalLower
        (historicalRestrictedParent lengths) = 2 ∧
      (historicalRestrictedVector (0 : Fin 2)).val = 7 ∧
      (historicalRestrictedVector (1 : Fin 2)).val = 8 ∧
      stableVector.family.transport.app historicalTailPoint historicalRestrictedVector =
        historicalPayload 2 := by
  refine ⟨false_profile_strict, live_fields_differ, ?_, rfl, rfl, rfl, ?_⟩
  · exact congrArg (fun live =>
      (⟨(2 : Fin 3), live⟩ : historicalContext.context.obj historicalLower)) live_fields_merge
  · rw [Value.stable_transport]
    rfl

private abbrev historicalValue : Value historicalMetadata :=
  .stable (.id historicalMetadata) historicalVector
private abbrev historicalComputation : Computation historicalMetadata := .free historicalValue
private abbrev historicalWeakened : Computation historicalContext :=
  .subst historicalDescriptor historicalComputation
private abbrev historicalReordered : Tail entries := .append .assignment historicalMetadata
private abbrev historicalReorder : Substitution historicalReordered historicalContext :=
  (Substitution.snd _ _).pair (.fst _ _)

private theorem historical_payload_cast {a b : Fin 3} (same : a = b) :
    cast (congrArg historicalVector same) (historicalPayload a) = historicalPayload b := by
  cases same
  rfl

private def historicalValueSection : Section historicalValue.interpret where
  app x := ↾fun _ => historicalPayload
    (StableAppend.read (Substitution.id historicalMetadata).interpret ⟨x.1, x.2.1⟩ x.2.2)
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro _
    change historicalPayload _ = historicalValue.interpret.map f (historicalPayload _)
    rw [Value.stable_world]
    exact (historical_payload_cast
      (StableAppend.read_total (Substitution.id historicalMetadata).interpret f)).symm

private noncomputable def historicalSection : Section historicalComputation.interpret.A :=
  historicalValueSection ≫ FutureEvidence.unit historicalValue.interpret
private noncomputable def historicalBody : Body historicalComputation.interpret :=
  SectionExtension.restrict (unitLift historicalMetadata.context)
    historicalComputation.interpret.A historicalSection
private abbrev historicalBodyPoint : (singletonContext historicalMetadata.context).Elements :=
  ⟨0, ⟨false, (2 : Fin 3)⟩⟩
private abbrev historicalBoundaryPoint :=
  (CategoryOfElements.map (unitLift historicalMetadata.context)).obj historicalBodyPoint
private def singletonIncluded : (Behavior.pure (B := entries) false).Included both :=
  singleton_included both false (mem_carrier false)
private abbrev historicalReorderedPoint : (totalFunctor historicalReordered.context).Elements :=
  ⟨0, ⟨Behavior.pure false, ⟨Assignment.restrict singletonIncluded lengths, (2 : Fin 3)⟩⟩⟩

private theorem historical_extension_at_boundary :
    (historicalComputation.extension.1 historicalBody).app historicalBoundaryPoint PUnit.unit =
      Behavior.pure (B := historicalValue.interpret) (c := historicalBoundaryPoint)
        (historicalPayload 2) := by
  have boundary := Computation.extension_unit historicalComputation historicalBody
  exact congrArg (fun s => s.app historicalBodyPoint PUnit.unit) boundary

private theorem historical_reordered_at_boundary :
    ((Computation.subst (historicalReorder.comp historicalDescriptor)
      historicalComputation).extension.1
      (TailSubstitution.body (historicalReorder.comp historicalDescriptor).interpret
        historicalBody)).app historicalReorderedPoint PUnit.unit =
      Behavior.pure (B := historicalValue.interpret) (c := historicalBoundaryPoint)
        (historicalPayload 2) := by
  have pull := TailSubstitution.extend_pull
    (historicalReorder.comp historicalDescriptor).interpret historicalComputation.family
    historicalBody
  have value := congrArg (fun s => s.app historicalReorderedPoint PUnit.unit) pull
  exact value.trans historical_extension_at_boundary

open scoped Classical in
/-- Reordering uses the exact algebra comparison and an inhabited body with observable payload. -/
theorem stable_code_reordered_extension :
    (Computation.subst historicalReorder historicalWeakened).extension.1
        (TailSubstitution.body historicalReorder.interpret
          (TailSubstitution.body historicalDescriptor.interpret historicalBody)) ≫
        ((Algebra.reindexComposition (totalNatTrans historicalReorder.interpret.map)
          (totalNatTrans historicalDescriptor.interpret.map)).inv.app
            historicalComputation.interpret).f =
      (Computation.subst (historicalReorder.comp historicalDescriptor)
        historicalComputation).extension.1
        (TailSubstitution.body (historicalReorder.comp historicalDescriptor).interpret
          historicalBody) ∧
      (historicalReorder.comp historicalDescriptor).interpret.map =
        (Substitution.snd (A := entries) .assignment historicalMetadata).interpret.map ∧
      (((Computation.subst (historicalReorder.comp historicalDescriptor)
        historicalComputation).extension.1
        (TailSubstitution.body (historicalReorder.comp historicalDescriptor).interpret
          historicalBody)).app historicalReorderedPoint PUnit.unit).app
            (𝟙 historicalBoundaryPoint) = {historicalPayload 2} ∧
      (historicalPayload 2 (0 : Fin 2)).val = 7 ∧
      (historicalPayload 2 (1 : Fin 2)).val = 8 := by
  refine ⟨Computation.substitution_composition _ _ _ _, Substitution.pair_fst _ _,
    ?_, rfl, rfl⟩
  rw [historical_reordered_at_boundary]
  change {historicalValue.interpret.map (𝟙 historicalBoundaryPoint) (historicalPayload 2)} = _
  rw [historicalValue.interpret.map_id_apply]
  rfl

/-- A payload from another selected fiber cannot inhabit the code's actual fiber. -/
theorem stable_code_wrong_fibre_rejected : True := by
  fail_if_success
    have wrongFibre : stableVector.interpret.obj (historicalPoint 2 lengths) :=
      historicalPayload 1
  fail_if_success
    have wrongEmpty : stableVector.interpret.obj (historicalPoint 1 lengths) :=
      historicalPayload 0
  trivial

/-- An admitted code cannot distinguish live assignments merged by fully empty restriction. -/
theorem stable_code_current_readout_rejected :
    historicalContext.negative.restriction.app ⟨0, emptyProfile⟩ (historicalParent lengths) =
        historicalContext.negative.restriction.app ⟨0, emptyProfile⟩
          (historicalParent zeroAssignment) ∧
      Assignment.lookup lengths (witness false) = 1 ∧
      Assignment.lookup zeroAssignment (witness false) = 0 ∧
      ¬∃ code : Substitution historicalContext (.constant ((Functor.const (Fin 2)).obj Nat)),
        StableAppend.read code.interpret historicalUpper (historicalParent lengths) = 1 ∧
          StableAppend.read code.interpret historicalUpper (historicalParent zeroAssignment) = 0 := by
  have merged : historicalContext.negative.restriction.app ⟨0, emptyProfile⟩
      (historicalParent lengths) = historicalContext.negative.restriction.app ⟨0, emptyProfile⟩
      (historicalParent zeroAssignment) :=
    congrArg (fun live =>
      (⟨(2 : Fin 3), live⟩ : historicalContext.context.obj historicalEmpty)) empty_live_fields_merge
  refine ⟨merged, rfl, rfl, ?_⟩
  rintro ⟨code, first, second⟩
  have same := StableAppend.read_coalesces code.interpret ⟨0, emptyProfile⟩
    (historicalParent lengths) (historicalParent zeroAssignment) merged
  change StableAppend.read code.interpret historicalUpper (historicalParent lengths) =
    StableAppend.read code.interpret historicalUpper (historicalParent zeroAssignment) at same
  rw [first, second] at same
  exact (by decide : (1 : Nat) ≠ 0) same

end Minerva.Affect.Formation.Examples

/-- info: 'Minerva.Affect.Formation.Examples.weakened_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Examples.weakened_extension

/-- info: 'Minerva.Affect.Formation.Examples.weakened_current_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Examples.weakened_current_records

/-- info: 'Minerva.Affect.Formation.Examples.distinct_witness_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Examples.distinct_witness_lengths

/-- info: 'Minerva.Affect.Formation.Examples.reordered_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Examples.reordered_extension

/-- info: 'Minerva.Affect.Formation.Examples.reorder_preserves_assignment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Examples.reorder_preserves_assignment

/-- info: 'Minerva.Affect.Formation.Examples.stopped_retains_distinct_witnesses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Examples.stopped_retains_distinct_witnesses

/-- info: 'Minerva.Affect.Formation.Examples.stopped_payload_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Examples.stopped_payload_length

/-- info: 'Minerva.Affect.Formation.Examples.selected_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Examples.selected_extension

/-- info: 'Minerva.Affect.Formation.Examples.selection_respects_preceding_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Examples.selection_respects_preceding_field

/-- info: 'Minerva.Affect.Formation.Examples.oversized_selection_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Examples.oversized_selection_rejected

/-- info: 'Minerva.Affect.Formation.Examples.zero_selection_retains_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Examples.zero_selection_retains_bound

/-- info: 'Minerva.Affect.Formation.Examples.zero_selected_current_records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Examples.zero_selected_current_records

/-- info: 'Minerva.Affect.Formation.Examples.stable_code_historical_fibres' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Examples.stable_code_historical_fibres

/-- info: 'Minerva.Affect.Formation.Examples.stable_code_strict_restriction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Examples.stable_code_strict_restriction

/-- info: 'Minerva.Affect.Formation.Examples.stable_code_reordered_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Examples.stable_code_reordered_extension

/-- info: 'Minerva.Affect.Formation.Examples.stable_code_wrong_fibre_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Examples.stable_code_wrong_fibre_rejected

/-- info: 'Minerva.Affect.Formation.Examples.stable_code_current_readout_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Examples.stable_code_current_readout_rejected
