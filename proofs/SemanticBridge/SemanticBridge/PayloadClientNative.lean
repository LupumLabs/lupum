import SemanticBridge.PayloadClient
import SemanticBridge.PayloadNative

namespace SemanticBridge.PayloadClient

open Aeneas Aeneas.Std Result dependent_payload CategoryTheory
open MinervaExtract.ResultModel.State
open MinervaOrder.FutureEvidence.Polynomial.Coefficients

universe u

variable {Atom : Type u} [DecidableEq Atom] {root target : Finset Atom}
  {world future : Slice Bool} {index : Index} {payload : dependent_payload.Payload}
  {budget rest remaining : Usize} {first record : Record} {inputCode : Payload.Packet}
  {futureCode : List Nat}

def nativeRecord
    (checked : CallAt world future index payload budget inputCode
      (Payload.encodeReturn (.Ok first, rest)) futureCode (Payload.encodeReturn (.Ok record, remaining)))
    (layout : Layout Atom future.val.length 0 root) (scope : root ⟶ target)
    (agrees : DependentPayload.WorldAgrees future layout target) :
    PayloadRecord.Record layout scope (DependentPayload.indexFormula
      (DependentPayload.returnedInputs (Payload.accepted_return (accepted_second checked) rfl))) :=
  Payload.nativeRecord (accepted_second checked) layout scope agrees

theorem nativeRecord_bits
    (checked : CallAt world future index payload budget inputCode
      (Payload.encodeReturn (.Ok first, rest)) futureCode (Payload.encodeReturn (.Ok record, remaining)))
    (layout : Layout Atom future.val.length 0 root) (scope : root ⟶ target)
    (agrees : DependentPayload.WorldAgrees future layout target) :
    (nativeRecord checked layout scope agrees).decode.bits = record.payload.bits.val :=
  Payload.nativeRecord_bits (accepted_second checked) layout scope agrees

theorem nativeRecord_tag
    (checked : CallAt world future index payload budget inputCode
      (Payload.encodeReturn (.Ok first, rest)) futureCode (Payload.encodeReturn (.Ok record, remaining)))
    (layout : Layout Atom future.val.length 0 root) (scope : root ⟶ target)
    (agrees : DependentPayload.WorldAgrees future layout target) :
    (nativeRecord checked layout scope agrees).tag = DependentPayload.nativeSeal record.tag := rfl

theorem nativeRecord_input
    (checked : CallAt world future index payload budget inputCode
      (Payload.encodeReturn (.Ok first, rest)) futureCode (Payload.encodeReturn (.Ok record, remaining)))
    (layout : Layout Atom future.val.length 0 root) (scope : root ⟶ target)
    (agrees : DependentPayload.WorldAgrees future layout target) :
    (nativeRecord checked layout scope agrees).decode.input =
      ((DependentPayload.regionFormula future.val.length record.payload.input.clauses.val
        (DependentPayload.returnedNames (Payload.accepted_return (accepted_second checked) rfl)).input).native
          layout).restrict scope :=
  Payload.nativeRecord_input (accepted_second checked) layout scope agrees

theorem nativeRecord_index
    (checked : CallAt world future index payload budget inputCode
      (Payload.encodeReturn (.Ok first, rest)) futureCode (Payload.encodeReturn (.Ok record, remaining)))
    (layout : Layout Atom future.val.length 0 root) (scope : root ⟶ target) :
    ((DependentPayload.indexFormula (DependentPayload.returnedInputs
      (Payload.accepted_return (accepted_second checked) rfl))).native layout).restrict scope =
    ((DependentPayload.indexFormula (DependentPayload.returnedNames
      (Payload.accepted_return (accepted_second checked) rfl))).native layout).restrict scope :=
  Payload.nativeRecord_index (accepted_second checked) layout scope

theorem nativeRecord_packed
    (checked : CallAt world future index payload budget inputCode
      (Payload.encodeReturn (.Ok first, rest)) futureCode (Payload.encodeReturn (.Ok record, remaining)))
    (layout : Layout Atom future.val.length 0 root) (scope : root ⟶ target)
    (agrees : DependentPayload.WorldAgrees future layout target) :
    PayloadRecord.pack layout scope (DependentPayload.indexFormula
      (DependentPayload.returnedInputs (Payload.accepted_return (accepted_second checked) rfl)))
      (DependentPayload.regionFormula future.val.length first.payload.input.clauses.val
        (DependentPayload.returnedInputs (Payload.accepted_return (accepted_second checked) rfl)).input)
      first.payload.bits.val = some (nativeRecord checked layout scope agrees) :=
  Payload.nativeRecord_packed (accepted_second checked) layout scope agrees

theorem ready_runs
    (checked : Payload.CallAt world index payload budget inputCode (Payload.encodeReturn (.Ok first, rest)))
    (valid : DependentPayload.ValidInputs future.val.length first.index first.payload)
    (enough : DependentPayload.work first.index first.payload ≤ rest.val)
    (layout : Layout Atom future.val.length 0 root) (scope : root ⟶ target)
    (agrees : DependentPayload.WorldAgrees future layout target)
    (ready : (PayloadRecord.pack layout scope (DependentPayload.indexFormula valid)
      (DependentPayload.regionFormula future.val.length first.payload.input.clauses.val valid.input)
      first.payload.bits.val).isSome = true) :
    ∃ record remaining, run world future index payload budget = ok (.Ok record, remaining) ∧
      remaining.val = rest.val - DependentPayload.work first.index first.payload := by
  obtain ⟨record, remaining, returned, cost⟩ := DependentPayload.ready_returns future first.index first.payload
    valid rest enough layout scope agrees ready
  refine ⟨record, remaining, ?_, cost⟩
  rw [run, Payload.accepted_return checked rfl, chain_return]
  exact returned

theorem not_admitted_runs
    (checked : Payload.CallAt world index payload budget inputCode (Payload.encodeReturn (.Ok first, rest)))
    (valid : DependentPayload.ValidInputs future.val.length first.index first.payload)
    (enough : DependentPayload.work first.index first.payload ≤ rest.val)
    (layout : Layout Atom future.val.length 0 root) (scope : root ⟶ target)
    (agrees : DependentPayload.WorldAgrees future layout target)
    (refused : (PayloadRecord.pack layout scope (DependentPayload.indexFormula valid)
      (DependentPayload.regionFormula future.val.length first.payload.input.clauses.val valid.input)
      first.payload.bits.val).isSome = false) :
    ∃ remaining, run world future index payload budget = ok (.Err .NotAdmitted, remaining) ∧
      remaining.val = rest.val - DependentPayload.work first.index first.payload := by
  obtain ⟨remaining, returned, cost⟩ := DependentPayload.not_admitted_returns future first.index first.payload
    valid rest enough layout scope agrees refused
  refine ⟨remaining, ?_, cost⟩
  rw [run, Payload.accepted_return checked rfl, chain_return]
  exact returned

end SemanticBridge.PayloadClient

/-- info: 'SemanticBridge.PayloadClient.nativeRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadClient.nativeRecord
/-- info: 'SemanticBridge.PayloadClient.nativeRecord_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadClient.nativeRecord_bits
/-- info: 'SemanticBridge.PayloadClient.nativeRecord_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadClient.nativeRecord_tag
/-- info: 'SemanticBridge.PayloadClient.nativeRecord_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadClient.nativeRecord_input
/-- info: 'SemanticBridge.PayloadClient.nativeRecord_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadClient.nativeRecord_index
/-- info: 'SemanticBridge.PayloadClient.nativeRecord_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadClient.nativeRecord_packed
/-- info: 'SemanticBridge.PayloadClient.ready_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadClient.ready_runs
/-- info: 'SemanticBridge.PayloadClient.not_admitted_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadClient.not_admitted_runs
