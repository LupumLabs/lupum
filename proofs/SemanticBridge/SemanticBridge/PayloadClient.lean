import SemanticBridge.Payload
import ResultModel.State
import DependentPayload.Budget

namespace SemanticBridge.PayloadClient

open Aeneas Aeneas.Std Result dependent_payload
open MinervaExtract.ResultModel.State
open SemanticBridge.Payload

def run (world future : Slice Bool) (index : Index) (payload : dependent_payload.Payload)
    (budget : Usize) : Computation Record PackError Usize :=
  chain (dependent_payload.pack world index payload budget)
    (fun record remaining => dependent_payload.pack future record.index record.payload remaining)

def advance (future : Slice Bool) : DependentPayload.Outcome Record → DependentPayload.Outcome Record
  | (.Ok record, remaining) => DependentPayload.packModel future record.index record.payload remaining
  | (.Err error, remaining) => (.Err error, remaining)

def evaluate (world future : Slice Bool) (index : Index) (payload : dependent_payload.Payload)
    (budget : Usize) : DependentPayload.Outcome Record :=
  advance future (DependentPayload.packModel world index payload budget.val)

theorem run_model (world future : Slice Bool) (index : Index) (payload : dependent_payload.Payload)
    (budget : Usize) : ∃ out, run world future index payload budget = ok out ∧
      DependentPayload.observe out = evaluate world future index payload budget := by
  obtain ⟨⟨first, remaining⟩, returned, model⟩ := DependentPayload.pack world index payload budget
  unfold run evaluate
  rw [returned, ← model]
  cases first with
  | Err error => exact ⟨(.Err error, remaining), rfl, rfl⟩
  | Ok record =>
      rw [chain_return]
      exact DependentPayload.pack future record.index record.payload remaining

theorem returned_bound {world future : Slice Bool} {index : Index} {payload : dependent_payload.Payload}
    {budget : Usize} {out : core.result.Result Record PackError × Usize}
    (returned : run world future index payload budget = ok out) : out.2.val ≤ budget.val := by
  obtain ⟨⟨first, remaining⟩, packed, _⟩ := DependentPayload.pack world index payload budget
  have bound := DependentPayload.returned_bound packed
  rw [run, packed] at returned
  cases first with
  | Err error =>
    rw [chain_refusal] at returned
    cases Result.ok.inj returned
    exact bound
  | Ok record =>
    rw [chain_return] at returned
    exact (DependentPayload.returned_bound returned).trans bound

def CallAt (world future : Slice Bool) (index : Index) (payload : dependent_payload.Payload)
    (budget : Usize) (inputCode firstCode : Packet) (futureCode : List Nat) (finalCode : Packet) : Prop :=
  Payload.CallAt world index payload budget inputCode firstCode ∧
    encodeBits future.val = futureCode ∧
    ∃ out, run world future index payload budget = ok out ∧ encodeReturn out = finalCode

def checkAt (world future : Slice Bool) (index : Index) (payload : dependent_payload.Payload)
    (budget : Usize) (inputCode firstCode : Packet) (futureCode : List Nat) (finalCode : Packet) : Bool :=
  Payload.checkAt world index payload budget inputCode firstCode &&
    encodeBits future.val == futureCode &&
    encodeModel (evaluate world future index payload budget) == finalCode

theorem checkAt_iff (world future : Slice Bool) (index : Index) (payload : dependent_payload.Payload)
    (budget : Usize) (inputCode firstCode : Packet) (futureCode : List Nat) (finalCode : Packet) :
    checkAt world future index payload budget inputCode firstCode futureCode finalCode = true ↔
      CallAt world future index payload budget inputCode firstCode futureCode finalCode := by
  obtain ⟨actual, returned, model⟩ := run_model world future index payload budget
  simp only [checkAt, Bool.and_eq_true, beq_iff_eq, Payload.checkAt_iff, CallAt]
  constructor
  · rintro ⟨⟨first, futureCode⟩, finalCode⟩
    exact ⟨first, futureCode, actual, returned, by simpa only [encodeReturn, model] using finalCode⟩
  · rintro ⟨first, futureCode, out, run, finalCode⟩
    have same := Result.ok.inj (returned.symm.trans run)
    subst out
    exact ⟨⟨first, futureCode⟩, by simpa only [encodeReturn, model] using finalCode⟩

theorem checkAt_complete (world future : Slice Bool) (index : Index) (payload : dependent_payload.Payload)
    (budget : Usize) : ∃ first out,
      dependent_payload.pack world index payload budget = ok first ∧
      run world future index payload budget = ok out ∧
      checkAt world future index payload budget (encodeInput world index payload budget)
        (encodeReturn first) (encodeBits future.val) (encodeReturn out) = true := by
  obtain ⟨first, initial, _⟩ := DependentPayload.pack world index payload budget
  obtain ⟨out, returned, _⟩ := run_model world future index payload budget
  exact ⟨first, out, initial, returned,
    (checkAt_iff _ _ _ _ _ _ _ _ _).mpr ⟨⟨rfl, first, initial, rfl⟩, rfl, out, returned, rfl⟩⟩

theorem accepted_return {world future : Slice Bool} {index : Index} {payload : dependent_payload.Payload}
    {budget : Usize} {inputCode firstCode finalCode : Packet} {futureCode : List Nat}
    {out : core.result.Result Record PackError × Usize}
    (checked : CallAt world future index payload budget inputCode firstCode futureCode finalCode)
    (code : encodeReturn out = finalCode) : run world future index payload budget = ok out := by
  obtain ⟨_, _, actual, returned, encoded⟩ := checked
  exact (return_encoding_injective (encoded.trans code.symm)) ▸ returned

theorem accepted_second {world future : Slice Bool} {index : Index} {payload : dependent_payload.Payload}
    {budget remaining : Usize} {record : Record} {inputCode finalCode : Packet} {futureCode : List Nat}
    (checked : CallAt world future index payload budget inputCode
      (encodeReturn (.Ok record, remaining)) futureCode finalCode) :
    Payload.CallAt future record.index record.payload remaining
      (encodeInput future record.index record.payload remaining) finalCode := by
  obtain ⟨out, returned, encoded⟩ := checked.2.2
  rw [run, Payload.accepted_return checked.1 rfl, chain_return] at returned
  exact ⟨rfl, out, returned, encoded⟩

theorem accepted_first_refusal {world future : Slice Bool} {index : Index} {payload : dependent_payload.Payload}
    {budget remaining : Usize} {error : PackError} {inputCode finalCode : Packet} {futureCode : List Nat}
    (checked : CallAt world future index payload budget inputCode
      (encodeReturn (.Err error, remaining)) futureCode finalCode) :
    run world future index payload budget = ok (.Err error, remaining) := by
  rw [run, Payload.accepted_return checked.1 rfl, chain_refusal]

theorem accepted_success {world future : Slice Bool} {index : Index} {payload : dependent_payload.Payload}
    {budget remaining : Usize} {record : Record} {inputCode firstCode : Packet} {futureCode : List Nat}
    (checked : CallAt world future index payload budget inputCode firstCode futureCode
      (encodeReturn (.Ok record, remaining))) :
    ∃ first rest,
      dependent_payload.pack world index payload budget = ok (.Ok first, rest) ∧
      dependent_payload.pack future first.index first.payload rest = ok (.Ok record, remaining) := by
  exact (chain_success _ _ _ _).mp (accepted_return checked rfl)

theorem accepted_success_work {world future : Slice Bool} {index : Index} {payload : dependent_payload.Payload}
    {budget remaining : Usize} {record : Record} {inputCode firstCode : Packet} {futureCode : List Nat}
    (checked : CallAt world future index payload budget inputCode firstCode futureCode
      (encodeReturn (.Ok record, remaining))) :
    budget.val = remaining.val + (DependentPayload.work index payload + DependentPayload.work index payload) ∧
      record.world = future ∧ record.index = index ∧ record.payload = payload := by
  obtain ⟨first, rest, initial, final⟩ := accepted_success checked
  obtain ⟨_, firstCost, tag, _, firstRecord⟩ := Payload.accepted_success
    (show Payload.CallAt world index payload budget (encodeInput world index payload budget)
      (encodeReturn (.Ok first, rest)) from ⟨rfl, (.Ok first, rest), initial, rfl⟩)
  subst first
  obtain ⟨_, secondCost, tag, _, finalRecord⟩ := Payload.accepted_success
    (show Payload.CallAt future index payload rest (encodeInput future index payload rest)
      (encodeReturn (.Ok record, remaining)) from ⟨rfl, (.Ok record, remaining), final, rfl⟩)
  subst record
  exact ⟨by omega, rfl, rfl, rfl⟩

end SemanticBridge.PayloadClient

/-- info: 'SemanticBridge.PayloadClient.run_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadClient.run_model
/-- info: 'SemanticBridge.PayloadClient.checkAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadClient.checkAt_iff
/-- info: 'SemanticBridge.PayloadClient.checkAt_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadClient.checkAt_complete
/-- info: 'SemanticBridge.PayloadClient.accepted_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadClient.accepted_return
/-- info: 'SemanticBridge.PayloadClient.accepted_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadClient.accepted_second
/-- info: 'SemanticBridge.PayloadClient.accepted_first_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadClient.accepted_first_refusal
/-- info: 'SemanticBridge.PayloadClient.accepted_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadClient.accepted_success
/-- info: 'SemanticBridge.PayloadClient.accepted_success_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadClient.accepted_success_work

/-- info: 'SemanticBridge.PayloadClient.returned_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadClient.returned_bound
