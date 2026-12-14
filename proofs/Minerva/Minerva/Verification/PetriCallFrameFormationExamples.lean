import Minerva.Verification.PetriCallFrameFormation
import Minerva.Verification.PetriCallFrameReturnExamples

namespace Minerva.Verification.PetriCallFrame.FormationExamples

open _root_.Petri.CallFrame CategoryTheory
open minerva.metis.petri ObservationFormation

private def boolean : TypedValue (contextOf [] [.boolean false]) .boolean :=
  ⟨.result 0, by simp [infer, contextOf, typeOf]⟩

theorem same_type_distinct_observations :
    ((evaluationMap (C := Discrete PUnit) boolean).app ⟨PUnit.unit⟩
      ⟨Realization.ofValues [] [.boolean false]⟩).down.val ≠
    ((evaluationMap (C := Discrete PUnit) boolean).app ⟨PUnit.unit⟩
      ⟨Realization.ofValues [] [.boolean true]⟩).down.val := by
  have left := boolean.evaluate_eq (Realization.ofValues [] [.boolean false]) (.boolean false)
    (by simp [boolean, decode, Realization.ofValues])
  have right := boolean.evaluate_eq (Realization.ofValues [] [.boolean true]) (.boolean true)
    (by simp [boolean, decode, Realization.ofValues])
  change (boolean.evaluate (Realization.ofValues [] [.boolean false])).val ≠
    (boolean.evaluate (Realization.ofValues [] [.boolean true])).val
  rw [left, right]
  intro same
  cases same

theorem identity_uses_destination_values :
    ((ResultSubstitution.Typed.identity (contextOf [] [.boolean false])).pullback
      (Realization.ofValues [] [.boolean true])).results = [.boolean true] := by
  rw [ResultSubstitution.Typed.pullback_identity]
  rfl

theorem swapped_owner_and_record (owner : fusion.Execution) (record : fusion.Record) :
    ((ReturnExamples.swap_corresponds [] (.owner owner) (.record record)).typed.pullback
      (Realization.ofValues [] [.record record, .owner owner])).results =
        [.owner owner, .record record] := by
  have exact := ResultSubstitution.Typed.pullback_unique
    (ReturnExamples.swap_corresponds [] (.owner owner) (.record record)).typed
    (Realization.ofValues [] [.record record, .owner owner])
    (Realization.ofValues [] [.owner owner, .record record]) rfl
    (ReturnExamples.swap_corresponds [] (.owner owner) (.record record))
  exact congrArg Realization.results exact

private def referenceResult : ResultSubstitution 1 1 where
  entry index := ⟨.reference (resultValue index).val, by simpa only [inScope] using (resultValue index).property⟩

private theorem referenceResult_typed (owner : fusion.Execution) :
    referenceResult.Typed (contextOf [] [.reference (.owner owner)]) (contextOf [] [.owner owner]) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro index
  simp [referenceResult, resultValue, infer, contextOf, typeOf]

theorem constructed_observation (owner : fusion.Execution) :
    ((referenceResult_typed owner).pullback (Realization.ofValues [] [.owner owner])).results =
      [.reference (.owner owner)] := by
  have exact := (referenceResult_typed owner).pullback_corresponds
    (Realization.ofValues [] [.owner owner])
  have entry := exact.entries ⟨0, by decide⟩
  have length := exact.source_length
  apply List.ext_getElem?
  intro index
  cases index with
  | zero => simpa [referenceResult, resultValue, decode, Realization.ofValues] using entry.symm
  | succ index => rw [List.getElem?_eq_none (by omega)]; simp

theorem lifted_return_preserves_complete_packet (owner : fusion.Execution) (record : fusion.Record) :
    (((ReturnExamples.swap_corresponds [] (.boolean false) (.boolean true)).typed.lift
      (typeOf (.pair (.owner owner) (.record record)))).pullback
        ((Realization.ofValues [] [.boolean true, .boolean false]).append
          (.pair (.owner owner) (.record record)))).results =
      [.boolean false, .boolean true, .pair (.owner owner) (.record record)] := by
  rw [ResultSubstitution.Typed.pullback_lift
    (ReturnExamples.swap_corresponds [] (.boolean false) (.boolean true)).typed
    (Realization.ofValues [] [.boolean true, .boolean false]) (.pair (.owner owner) (.record record))]
  have exact := ResultSubstitution.Typed.pullback_unique
    (ReturnExamples.swap_corresponds [] (.boolean false) (.boolean true)).typed
    (Realization.ofValues [] [.boolean true, .boolean false])
    (Realization.ofValues [] [.boolean false, .boolean true]) rfl
    (ReturnExamples.swap_corresponds [] (.boolean false) (.boolean true))
  rw [exact]
  rfl

theorem substituted_fault_cannot_bind {source target : Nat}
    {mapping : ResultSubstitution source target} {before after : ValueContext}
    (typed : mapping.Typed before after) (environment : Realization after)
    (call : Call) (error : Aeneas.Std.Error)
    (failed : callMeaning (typed.pullback environment).inputs (typed.pullback environment).results call =
      some (.fail error)) (calls : List Call) (returned : Datum) (values : List Datum) :
    ¬ Calls environment.inputs environment.results (mapping.call call :: calls) (returned :: values) :=
  failed_call_cannot_bind ((typed.callMeaning_pullback environment call).trans failed) calls returned values

theorem substituted_divergence_cannot_bind {source target : Nat}
    {mapping : ResultSubstitution source target} {before after : ValueContext}
    (typed : mapping.Typed before after) (environment : Realization after)
    (call : Call)
    (diverged : callMeaning (typed.pullback environment).inputs (typed.pullback environment).results call =
      some .div) (calls : List Call) (returned : Datum) (values : List Datum) :
    ¬ Calls environment.inputs environment.results (mapping.call call :: calls) (returned :: values) :=
  divergent_call_cannot_bind ((typed.callMeaning_pullback environment call).trans diverged) calls returned values

end Minerva.Verification.PetriCallFrame.FormationExamples

/-- info: 'Minerva.Verification.PetriCallFrame.FormationExamples.same_type_distinct_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.FormationExamples.same_type_distinct_observations

/-- info: 'Minerva.Verification.PetriCallFrame.FormationExamples.identity_uses_destination_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.FormationExamples.identity_uses_destination_values

/-- info: 'Minerva.Verification.PetriCallFrame.FormationExamples.swapped_owner_and_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.FormationExamples.swapped_owner_and_record

/-- info: 'Minerva.Verification.PetriCallFrame.FormationExamples.constructed_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.FormationExamples.constructed_observation

/-- info: 'Minerva.Verification.PetriCallFrame.FormationExamples.lifted_return_preserves_complete_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.FormationExamples.lifted_return_preserves_complete_packet

/-- info: 'Minerva.Verification.PetriCallFrame.FormationExamples.substituted_fault_cannot_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.FormationExamples.substituted_fault_cannot_bind

/-- info: 'Minerva.Verification.PetriCallFrame.FormationExamples.substituted_divergence_cannot_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.FormationExamples.substituted_divergence_cannot_bind
