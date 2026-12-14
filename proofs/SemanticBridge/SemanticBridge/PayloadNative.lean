import SemanticBridge.Payload
import DependentPayload.Native

namespace SemanticBridge.Payload

open Aeneas Aeneas.Std Result dependent_payload CategoryTheory
open MinervaOrder.FutureEvidence.Polynomial.Coefficients

universe u

variable {Atom : Type u} [DecidableEq Atom] {root target : Finset Atom}
  {world : Slice Bool} {index : Index} {payload : Payload} {budget remaining : Usize}
  {record : Record} {inputCode : Packet}

def nativeRecord
    (checked : CallAt world index payload budget inputCode (encodeReturn (.Ok record, remaining)))
    (layout : Layout Atom world.val.length 0 root) (scope : root ⟶ target)
    (agrees : DependentPayload.WorldAgrees world layout target) :
    PayloadRecord.Record layout scope
      (DependentPayload.indexFormula (DependentPayload.returnedInputs (accepted_return checked rfl))) :=
  DependentPayload.returnedRecord (accepted_return checked rfl) layout scope agrees

theorem nativeRecord_bits
    (checked : CallAt world index payload budget inputCode (encodeReturn (.Ok record, remaining)))
    (layout : Layout Atom world.val.length 0 root) (scope : root ⟶ target)
    (agrees : DependentPayload.WorldAgrees world layout target) :
    (nativeRecord checked layout scope agrees).decode.bits = record.payload.bits.val :=
  DependentPayload.returnedRecord_bits (accepted_return checked rfl) layout scope agrees

theorem nativeRecord_input
    (checked : CallAt world index payload budget inputCode (encodeReturn (.Ok record, remaining)))
    (layout : Layout Atom world.val.length 0 root) (scope : root ⟶ target)
    (agrees : DependentPayload.WorldAgrees world layout target) :
    (nativeRecord checked layout scope agrees).decode.input =
      ((DependentPayload.regionFormula world.val.length record.payload.input.clauses.val
        (DependentPayload.returnedNames (accepted_return checked rfl)).input).native layout).restrict scope :=
  DependentPayload.returnedRecord_input (accepted_return checked rfl) layout scope agrees

theorem nativeRecord_index
    (checked : CallAt world index payload budget inputCode (encodeReturn (.Ok record, remaining)))
    (layout : Layout Atom world.val.length 0 root) (scope : root ⟶ target) :
    ((DependentPayload.indexFormula
      (DependentPayload.returnedInputs (accepted_return checked rfl))).native layout).restrict scope =
    ((DependentPayload.indexFormula
      (DependentPayload.returnedNames (accepted_return checked rfl))).native layout).restrict scope :=
  DependentPayload.returnedRecord_index (accepted_return checked rfl) layout scope

theorem nativeRecord_packed
    (checked : CallAt world index payload budget inputCode (encodeReturn (.Ok record, remaining)))
    (layout : Layout Atom world.val.length 0 root) (scope : root ⟶ target)
    (agrees : DependentPayload.WorldAgrees world layout target) :
    PayloadRecord.pack layout scope
      (DependentPayload.indexFormula (DependentPayload.returnedInputs (accepted_return checked rfl)))
      (DependentPayload.regionFormula world.val.length payload.input.clauses.val
        (DependentPayload.returnedInputs (accepted_return checked rfl)).input) payload.bits.val =
      some (nativeRecord checked layout scope agrees) :=
  DependentPayload.returnedRecord_packed (accepted_return checked rfl) layout scope agrees

end SemanticBridge.Payload

/-- info: 'SemanticBridge.Payload.nativeRecord_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.nativeRecord_bits
/-- info: 'SemanticBridge.Payload.nativeRecord_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.nativeRecord_input
/-- info: 'SemanticBridge.Payload.nativeRecord_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.nativeRecord_index
/-- info: 'SemanticBridge.Payload.nativeRecord_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.nativeRecord_packed
