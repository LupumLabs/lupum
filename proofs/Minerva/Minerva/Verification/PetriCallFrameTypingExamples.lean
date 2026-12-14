import Minerva.Verification.PetriCallFrameTypedReturn
import Minerva.Verification.PetriCallFrameReturnExamples

namespace Minerva.Verification.PetriCallFrame.TypingExamples

open _root_.Petri.CallFrame
open minerva.metis.petri

theorem scope_valid_projection_rejected (owner : fusion.Execution) :
    inScope 1 (.project (.result 0) (.tuple 0)) = true ∧
    infer (contextOf [] [.owner owner]) (.project (.result 0) (.tuple 0)) = none := by
  simp [inScope, infer_exact, decode, projectDatum]

theorem optional_payload_requires_presence (content : affine.AffineContent) :
    infer (contextOf [] [.absent])
      (.project (.result 0) (.named "core::option::Option.Some.0")) = none ∧
    infer (contextOf [] [.present (.content content)])
      (.project (.result 0) (.named "core::option::Option.Some.0")) = some .content ∧
    decode [] [.present (.content content)]
      (.project (.result 0) (.named "core::option::Option.Some.0")) = some (.content content) := by
  simp [infer_exact, decode, projectDatum, typeOf]

theorem unknown_inputs_and_results_rejected :
    infer (contextOf [] []) (.input "missing") = none ∧
    infer (contextOf [] []) (.result 0) = none := by
  simp [infer, contextOf]

theorem shadowing_preserves_first_type (owner : fusion.Execution) (record : fusion.Record) :
    infer (contextOf [("value", .owner owner), ("value", .record record)] []) (.input "value") =
      some .owner := by
  simp [infer, contextOf, typeOf]

theorem malformed_selection_rejected :
    inScope 0 (.construct "vave::petri::Selection" [.usize 0, .usize 1]) = true ∧
    infer (contextOf [] []) (.construct "vave::petri::Selection" [.usize 0, .usize 1]) = none := by
  simp [inScope, valuesInScope, infer, inferValues, constructType]

theorem report_constructor_admitted (prepared : vave.petri.Prepared) (state : vave.petri.State)
    (commit nextCommit : Bool) :
    infer (contextOf [] [.prepared prepared, .boolean commit, .boolean nextCommit, .state state])
      (.construct "vave::petri::Report" [.reference (.result 0), .result 1, .result 2, .result 3]) =
      some .report := by
  simp [infer, inferValues, constructType, contextOf, typeOf]

theorem returned_fields_admitted (inputs : Inputs) (earlier : List Datum)
    (owner : fusion.Execution) (record : fusion.Record) :
    infer (contextOf inputs (earlier ++ [.pair (.owner owner) (.record record)]))
      (.project (returnedValue earlier.length).val (.tuple 0)) = some .owner ∧
    infer (contextOf inputs (earlier ++ [.pair (.owner owner) (.record record)]))
      (.project (returnedValue earlier.length).val (.tuple 1)) = some .record := by
  simp [infer_returned_projection, typeOf, projectType]

theorem swap_requires_type_agreement (owner : fusion.Execution) (record : fusion.Record) :
    ReturnExamples.swap.Typed (contextOf [] [.owner owner, .record record])
      (contextOf [] [.record record, .owner owner]) ∧
    ¬ ReturnExamples.swap.Typed (contextOf [] [.owner owner, .record record])
      (contextOf [] [.owner owner, .record record]) := by
  refine ⟨(ReturnExamples.swap_corresponds [] (.owner owner) (.record record)).typed, ?_⟩
  intro typed
  have entry := typed.entries ⟨0, by decide⟩
  simp [ReturnExamples.swap, resultValue, infer, contextOf, typeOf] at entry

theorem type_agreement_does_not_preserve_values :
    (ResultSubstitution.identity 1).Typed (contextOf [] [.boolean false])
      (contextOf [] [.boolean true]) ∧
    ¬ (ResultSubstitution.identity 1).Corresponds [] [.boolean false] [.boolean true] := by
  constructor
  · exact ResultSubstitution.Typed.identity (contextOf [] [.boolean false])
  · intro agree
    have entry := agree.entries ⟨0, by decide⟩
    simp [ResultSubstitution.identity, resultValue, decode] at entry

end Minerva.Verification.PetriCallFrame.TypingExamples

/-- info: 'Minerva.Verification.PetriCallFrame.TypingExamples.scope_valid_projection_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.TypingExamples.scope_valid_projection_rejected

/-- info: 'Minerva.Verification.PetriCallFrame.TypingExamples.optional_payload_requires_presence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.TypingExamples.optional_payload_requires_presence

/-- info: 'Minerva.Verification.PetriCallFrame.TypingExamples.unknown_inputs_and_results_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.TypingExamples.unknown_inputs_and_results_rejected

/-- info: 'Minerva.Verification.PetriCallFrame.TypingExamples.shadowing_preserves_first_type' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.TypingExamples.shadowing_preserves_first_type

/-- info: 'Minerva.Verification.PetriCallFrame.TypingExamples.malformed_selection_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.TypingExamples.malformed_selection_rejected

/-- info: 'Minerva.Verification.PetriCallFrame.TypingExamples.report_constructor_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.TypingExamples.report_constructor_admitted

/-- info: 'Minerva.Verification.PetriCallFrame.TypingExamples.returned_fields_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.TypingExamples.returned_fields_admitted

/-- info: 'Minerva.Verification.PetriCallFrame.TypingExamples.swap_requires_type_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.TypingExamples.swap_requires_type_agreement

/-- info: 'Minerva.Verification.PetriCallFrame.TypingExamples.type_agreement_does_not_preserve_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.TypingExamples.type_agreement_does_not_preserve_values
