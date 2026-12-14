import SemanticBridge.PayloadClient
import DependentPayload.TransformFrame

namespace SemanticBridge.PayloadTransform

open Aeneas Aeneas.Std Result dependent_payload
open DependentPayload.Transform

inductive Error where
  | pack (error : PackError)
  | transform (refusal : transform.Refusal)

abbrev Buffers := Slice Usize × Slice Usize × Slice Bool
abbrev Output := core.result.Result transform.Transformed Error × Buffers × Usize

def ofTransform (out : RawOutput) : Output :=
  (match out.1 with
    | .Ok value => .Ok value
    | .Err refusal => .Err (.transform refusal), out.2)

def advance (ends atoms : Slice Usize) (bits : Slice Bool)
    (packed : core.result.Result Record PackError × Usize) : Result Output :=
  match packed with
  | (.Err error, remaining) => ok (.Err (.pack error), (ends, atoms, bits), remaining)
  | (.Ok record, remaining) => do
    let out ← transform.transform record ends atoms bits remaining
    pure (ofTransform out)

def run (world future : Slice Bool) (index : Index) (payload : dependent_payload.Payload)
    (ends atoms : Slice Usize) (bits : Slice Bool) (budget : Usize) : Result Output := do
  let packed ← PayloadClient.run world future index payload budget
  advance ends atoms bits packed

def written (out : Output) : transform.Written :=
  match out.1 with
  | .Ok value => value.written
  | .Err (.transform refusal) => refusal.written
  | .Err (.pack _) => ⟨0#usize, 0#usize, 0#usize⟩

def outputState (out : Output) : State :=
  state out.2.1.1 out.2.1.2.1 out.2.1.2.2 (written out) out.2.2

theorem ofTransform_state (out : RawOutput) : outputState (ofTransform out) = (observe out).2 := by
  rcases out with ⟨result, buffers, rest⟩
  cases result <;> rfl

theorem run_total (world future : Slice Bool) (index : Index) (payload : dependent_payload.Payload)
    (ends atoms : Slice Usize) (bits : Slice Bool) (budget : Usize) :
    ∃ out, run world future index payload ends atoms bits budget = ok out := by
  obtain ⟨⟨result, remaining⟩, returned, _⟩ := PayloadClient.run_model world future index payload budget
  rw [run, returned, bind_tc_ok]
  cases result with
  | Err error => exact ⟨_, rfl⟩
  | Ok record =>
    obtain ⟨out, returned, _⟩ := DependentPayload.Transform.transform record ends atoms bits remaining
    exact ⟨ofTransform out, by simp only [advance, returned, bind_tc_ok, pure]⟩

variable {world future : Slice Bool} {index : Index} {payload : dependent_payload.Payload}
  {ends atoms : Slice Usize} {bits : Slice Bool} {budget remaining rest : Usize}
  {record : Record} {inputCode firstCode : Payload.Packet} {futureCode : List Nat}

theorem accepted_refusal {error : PackError}
    (checked : PayloadClient.CallAt world future index payload budget inputCode firstCode futureCode
      (Payload.encodeReturn (.Err error, remaining))) :
    run world future index payload ends atoms bits budget =
      ok (.Err (.pack error), (ends, atoms, bits), remaining) := by
  rw [run, PayloadClient.accepted_return checked rfl, bind_tc_ok]
  rfl

theorem accepted_transform
    (checked : PayloadClient.CallAt world future index payload budget inputCode firstCode futureCode
      (Payload.encodeReturn (.Ok record, remaining))) :
    run world future index payload ends atoms bits budget = (do
      let out ← transform.transform record ends atoms bits remaining
      pure (ofTransform out)) := by
  rw [run, PayloadClient.accepted_return checked rfl, bind_tc_ok]
  rfl

theorem returned_transform {out : Output}
    (checked : PayloadClient.CallAt world future index payload budget inputCode firstCode futureCode
      (Payload.encodeReturn (.Ok record, remaining)))
    (returned : run world future index payload ends atoms bits budget = ok out) :
    ∃ actual, transform.transform record ends atoms bits remaining = ok actual ∧ ofTransform actual = out := by
  obtain ⟨actual, transformed, _⟩ := DependentPayload.Transform.transform record ends atoms bits remaining
  rw [accepted_transform checked, transformed, bind_tc_ok] at returned
  exact ⟨actual, transformed, Result.ok.inj returned⟩

theorem returned_success {value : transform.Transformed} {buffers : Buffers}
    (checked : PayloadClient.CallAt world future index payload budget inputCode firstCode futureCode
      (Payload.encodeReturn (.Ok record, remaining)))
    (returned : run world future index payload ends atoms bits budget = ok (.Ok value, buffers, rest)) :
    transform.transform record ends atoms bits remaining = ok (.Ok value, buffers, rest) := by
  obtain ⟨⟨result, actualBuffers, actualRest⟩, transformed, same⟩ := returned_transform checked returned
  cases result with
  | Err refusal => cases same
  | Ok actual =>
    cases same
    exact transformed

theorem returned_refusal {refusal : transform.Refusal} {buffers : Buffers}
    (checked : PayloadClient.CallAt world future index payload budget inputCode firstCode futureCode
      (Payload.encodeReturn (.Ok record, remaining)))
    (returned : run world future index payload ends atoms bits budget =
      ok (.Err (.transform refusal), buffers, rest)) :
    transform.transform record ends atoms bits remaining = ok (.Err refusal, buffers, rest) := by
  obtain ⟨⟨result, actualBuffers, actualRest⟩, transformed, same⟩ := returned_transform checked returned
  cases result with
  | Ok actual => cases same
  | Err actual =>
    cases same
    exact transformed

private theorem budget_frame (ends atoms : Slice Usize) (bits : Slice Bool) (budget remaining : Usize)
    (bound : remaining.val ≤ budget.val) :
    Frame (state ends atoms bits ⟨0#usize, 0#usize, 0#usize⟩ budget)
      (state ends atoms bits ⟨0#usize, 0#usize, 0#usize⟩ remaining) :=
  ⟨rfl, rfl, rfl, initial_bounded _ _ _ _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    bound, rfl, rfl, rfl⟩

theorem returned_frame {out : Output}
    (returned : run world future index payload ends atoms bits budget = ok out) :
    Frame (state ends atoms bits ⟨0#usize, 0#usize, 0#usize⟩ budget) (outputState out) := by
  obtain ⟨⟨packed, remaining⟩, client, _⟩ := PayloadClient.run_model world future index payload budget
  have first := budget_frame ends atoms bits budget remaining (PayloadClient.returned_bound client)
  rw [run, client, bind_tc_ok] at returned
  cases packed with
  | Err error =>
    cases Result.ok.inj returned
    exact first
  | Ok record =>
    obtain ⟨actual, transformed, _⟩ := DependentPayload.Transform.transform record ends atoms bits remaining
    simp only [advance, transformed, bind_tc_ok] at returned
    cases Result.ok.inj returned
    rw [ofTransform_state]
    exact first.trans (DependentPayload.Transform.returned_frame transformed)

theorem returned_bound {out : Output}
    (returned : run world future index payload ends atoms bits budget = ok out) : out.2.2.val ≤ budget.val :=
  (returned_frame returned).work

theorem success_work {value : transform.Transformed} {buffers : Buffers}
    (checked : PayloadClient.CallAt world future index payload budget inputCode firstCode futureCode
      (Payload.encodeReturn (.Ok record, remaining)))
    (returned : run world future index payload ends atoms bits budget = ok (.Ok value, buffers, rest)) :
    budget.val = rest.val + (DependentPayload.work index payload + DependentPayload.work index payload) +
      transformCost record := by
  have first := (PayloadClient.accepted_success_work checked).1
  have second := (DependentPayload.Transform.returned_success
    (returned_success checked returned)).2.2.2.2.2.2.2.work_eq
  change rest.val + transformCost record = remaining.val at second
  omega

theorem completes
    (checked : PayloadClient.CallAt world future index payload budget inputCode firstCode futureCode
      (Payload.encodeReturn (.Ok record, remaining)))
    (endsSpace : (DependentPayload.Materialization.output record.index record.payload).length ≤ ends.val.length)
    (atomSpace : (DependentPayload.Materialization.output record.index record.payload).flatten.length ≤ atoms.val.length)
    (bitSpace : record.payload.bits.val.length ≤ bits.val.length)
    (work : transformCost record ≤ remaining.val) :
    ∃ value buffers rest, run world future index payload ends atoms bits budget = ok (.Ok value, buffers, rest) := by
  obtain ⟨value, buffers, rest, transformed⟩ := DependentPayload.Transform.completes
    record ends atoms bits remaining endsSpace atomSpace bitSpace work
  exact ⟨value, buffers, rest, by rw [accepted_transform checked, transformed, bind_tc_ok]; rfl⟩

end SemanticBridge.PayloadTransform

/-- info: 'SemanticBridge.PayloadTransform.ofTransform_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadTransform.ofTransform_state

/-- info: 'SemanticBridge.PayloadTransform.run_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadTransform.run_total

/-- info: 'SemanticBridge.PayloadTransform.accepted_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadTransform.accepted_refusal

/-- info: 'SemanticBridge.PayloadTransform.accepted_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadTransform.accepted_transform

/-- info: 'SemanticBridge.PayloadTransform.returned_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadTransform.returned_transform

/-- info: 'SemanticBridge.PayloadTransform.returned_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadTransform.returned_success

/-- info: 'SemanticBridge.PayloadTransform.returned_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadTransform.returned_refusal

/-- info: 'SemanticBridge.PayloadTransform.returned_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadTransform.returned_frame

/-- info: 'SemanticBridge.PayloadTransform.returned_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadTransform.returned_bound

/-- info: 'SemanticBridge.PayloadTransform.success_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadTransform.success_work

/-- info: 'SemanticBridge.PayloadTransform.completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadTransform.completes
