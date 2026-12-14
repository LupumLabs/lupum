import Minerva.Verification.PetriCallFrameTypedSubstitution
import Minerva.Verification.PetriCallFrameReturn

/-!
# Typed consumption of the actual generated return

The consumer projects the record from the complete returned owner/record pair.
Generated failure and divergence remain inside `Result`; neither binds a result.
-/

namespace Minerva.Verification.PetriCallFrame

open _root_.Petri.CallFrame Aeneas Aeneas.Std
open minerva.metis.petri

theorem infer_returned (inputs : Inputs) (earlier : List Datum) (returned : Datum) :
    infer (contextOf inputs (earlier ++ [returned])) (returnedValue earlier.length).val =
      some (typeOf returned) := by
  rw [infer_exact, decode_returned]
  rfl

def typedReturn (inputs : Inputs) (earlier : List Datum) (returned : Datum) :
    TypedValue (contextOf inputs (earlier ++ [returned])) (typeOf returned) :=
  ⟨(returnedValue earlier.length).val, infer_returned inputs earlier returned⟩

theorem infer_returned_projection (inputs : Inputs) (earlier : List Datum)
    (returned : Datum) (field : Field) :
    infer (contextOf inputs (earlier ++ [returned]))
      (.project (returnedValue earlier.length).val field) = projectType (typeOf returned) field := by
  rw [infer_exact, decode_returned_projection, projectType_exact]

def typedReturnProjection (inputs : Inputs) (earlier : List Datum) (returned : Datum)
    (field : Field) (type : ValueType) (valid : projectType (typeOf returned) field = some type) :
    TypedValue (contextOf inputs (earlier ++ [returned])) type :=
  ⟨.project (returnedValue earlier.length).val field,
    (infer_returned_projection inputs earlier returned field).trans valid⟩

def retiredCall (result : Nat) : Call :=
  ⟨"minerva::metis::petri::fusion::Record::retired",
    [.reference (.project (.result result) (.tuple 1))]⟩

theorem returned_record_retired (inputs : Inputs) (earlier : List Datum)
    (owner : fusion.Execution) (record : fusion.Record) :
    callMeaning inputs (earlier ++ [.pair (.owner owner) (.record record)])
      (retiredCall earlier.length) = some (do
        let content ← fusion.Record.retired record
        pure (optional Datum.content content)) := by
  simp [retiredCall, callMeaning, decodeValues, decode, invoke, projectDatum]

theorem execute_return_retired (inputs : Inputs) (earlier : List Datum) (arguments : List Value)
    (source owner : fusion.Execution) (request : fusion.Request) (commit : Bool)
    (record : fusion.Record)
    (decoded : decodeValues inputs earlier arguments =
      some [.owner source, .request request, .boolean commit])
    (actual : fusion.Execution.execute source request commit = .ok (owner, record)) :
    callMeaning inputs earlier
      ⟨"minerva::metis::petri::fusion::Execution::execute", arguments⟩ =
        some (.ok (.pair (.owner owner) (.record record))) ∧
    infer (contextOf inputs (earlier ++ [.pair (.owner owner) (.record record)]))
      (.reference (.project (returnedValue earlier.length).val (.tuple 1))) =
        some (.reference .record) ∧
    callMeaning inputs (earlier ++ [.pair (.owner owner) (.record record)])
      (retiredCall earlier.length) = some (do
        let content ← fusion.Record.retired record
        pure (optional Datum.content content)) := by
  refine ⟨?_, ?_, returned_record_retired inputs earlier owner record⟩
  · simp [callMeaning, decoded, invoke, actual]
    rfl
  · simp [infer, infer_returned_projection, typeOf, projectType]

end Minerva.Verification.PetriCallFrame

/-- info: 'Minerva.Verification.PetriCallFrame.infer_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.infer_returned

/-- info: 'Minerva.Verification.PetriCallFrame.infer_returned_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.infer_returned_projection

/-- info: 'Minerva.Verification.PetriCallFrame.returned_record_retired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.returned_record_retired

/-- info: 'Minerva.Verification.PetriCallFrame.execute_return_retired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.execute_return_retired
