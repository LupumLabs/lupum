import SemanticBridge.PayloadTransform
import SemanticBridge.PayloadClientNative
import DependentPayload.TransformNative

namespace SemanticBridge.PayloadTransform

open Aeneas Aeneas.Std Result dependent_payload CategoryTheory
open MinervaOrder.FutureEvidence.Polynomial.Coefficients
open DependentPayload.Transform

universe u

theorem native_transform {Atom : Type u} [DecidableEq Atom] {root target : Finset Atom}
    {world future : Slice Bool} {index : Index} {payload : dependent_payload.Payload}
    {ends atoms : Slice Usize} {bits : Slice Bool} {budget firstRest remaining rest : Usize}
    {first record : Record} {inputCode : Payload.Packet} {futureCode : List Nat}
    {value : transform.Transformed} {buffers : Buffers}
    (checked : PayloadClient.CallAt world future index payload budget inputCode
      (Payload.encodeReturn (.Ok first, firstRest)) futureCode (Payload.encodeReturn (.Ok record, remaining)))
    (returned : run world future index payload ends atoms bits budget = ok (.Ok value, buffers, rest))
    (layout : Layout Atom future.val.length 0 root) (scope : root ⟶ target)
    (agrees : DependentPayload.WorldAgrees future layout target) :
    ((DependentPayload.regionFormula future.val.length (decodedRegion value).clauses.val
      (returnedValid (DependentPayload.returnedNames
        (Payload.accepted_return (PayloadClient.accepted_second checked) rfl))
          (returned_success checked returned))).native layout).restrict scope =
      (PayloadClient.nativeRecord checked layout scope agrees).decode.transform.input ∧
        value.bits.val.take value.written.bits.val =
          (PayloadClient.nativeRecord checked layout scope agrees).decode.transform.bits :=
  packed_transform (Payload.accepted_return (PayloadClient.accepted_second checked) rfl)
    (returned_success checked returned) layout scope agrees

end SemanticBridge.PayloadTransform

/-- info: 'SemanticBridge.PayloadTransform.native_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadTransform.native_transform
