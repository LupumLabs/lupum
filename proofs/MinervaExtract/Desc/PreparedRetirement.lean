import Desc.PreparedBank

/-! The shared native return algorithm, conditional on local vector primitives.
Borrow writebacks are erased descriptions, not new live owners of consumed payloads. -/

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.Prepared.Retirement

/-- Contents and termination of each local primitive. Native backing is a separate interpretation. -/
structure Primitives {R : Type} (retire : desc.prepared.bank.Retirement R)
    (Valid : R → Prop) : Prop where
  booleans : ∀ storage values, Valid storage → ∃ next,
    retire.clear_booleans storage values = ok (alloc.vec.Vec.new Bool, next) ∧ Valid next
  events : ∀ storage values, Valid storage → ∃ next,
    retire.clear_events storage values = ok (alloc.vec.Vec.new desc.Event, next) ∧ Valid next
  packet : ∀ storage values packet, Valid storage → values.val = packet.toList → ∃ next,
    retire.detach_packet storage values = ok ((alloc.vec.Vec.new desc.Packet, packet), next) ∧ Valid next

inductive Action where
  | booleans (values : alloc.vec.Vec Bool)
  | events (values : alloc.vec.Vec desc.Event)
  | packet (values : alloc.vec.Vec desc.Packet)

inductive Call {R : Type} (retire : desc.prepared.bank.Retirement R) : R → Action → R → Prop where
  | booleans {storage values result next}
      (call : retire.clear_booleans storage values = ok (result, next)) :
      Call retire storage (.booleans values) next
  | events {storage values result next}
      (call : retire.clear_events storage values = ok (result, next)) :
      Call retire storage (.events values) next
  | packet {storage values result next}
      (call : retire.detach_packet storage values = ok (result, next)) :
      Call retire storage (.packet values) next

inductive Calls {R : Type} (retire : desc.prepared.bank.Retirement R) : R → List Action → R → Prop where
  | nil (storage) : Calls retire storage [] storage
  | cons {storage action middle rest next}
      (head : Call retire storage action middle) (tail : Calls retire middle rest next) :
      Calls retire storage (action :: rest) next

def plan (state : desc.State) (cumulative : alloc.vec.Vec desc.Event) (outcome : desc.Outcome)
    (packet : Option desc.Packet) : List Action :=
  [.booleans state.prefix, .events cumulative, .events outcome.trace, .packet outcome.history] ++
    packet.toList.map (fun p => .booleans p.view.prefix) ++
    outcome.resource.toList.map (fun r => .booleans r.prefix)

def returned (remaining : Bank.Buffers) (packet : Option desc.Packet) (resource : Option desc.State) :
    Bank.Buffers := {
  «prefix» := alloc.vec.Vec.new Bool
  trace := alloc.vec.Vec.new desc.Event
  history := if packet.isSome then alloc.vec.Vec.new desc.Packet else remaining.history
  view := if packet.isSome then alloc.vec.Vec.new Bool else remaining.view
  resource := if resource.isSome then alloc.vec.Vec.new Bool else remaining.resource
  cumulative := alloc.vec.Vec.new desc.Event }

/-- The generated return fixes empty contents and the actual primitive post-state. -/
theorem reclaim {R : Type} (retire : desc.prepared.bank.Retirement R)
    {Valid : R → Prop} (law : Primitives retire Valid) (remaining : Bank.Buffers)
    (state : desc.State) (cumulative : alloc.vec.Vec desc.Event) (outcome : desc.Outcome)
    (packet : Option desc.Packet) (single : outcome.history.val = packet.toList)
    (storage : R) (valid : Valid storage) :
    ∃ next, desc.prepared.bank.Buffers.reclaim retire remaining state cumulative outcome storage =
      ok (returned remaining packet outcome.resource, next) ∧ Valid next ∧
      Calls retire storage (plan state cumulative outcome packet) next := by
  obtain ⟨s1, prefixCall, v1⟩ := law.booleans storage state.prefix valid
  obtain ⟨s2, cumulativeCall, v2⟩ := law.events s1 cumulative v1
  obtain ⟨s3, traceCall, v3⟩ := law.events s2 outcome.trace v2
  obtain ⟨s4, packetCall, v4⟩ := law.packet s3 outcome.history packet v3 single
  cases packet with
  | none =>
    cases resource : outcome.resource with
    | none =>
      refine ⟨s4, ?_, v4, ?_⟩
      · simp [desc.prepared.bank.Buffers.reclaim, prefixCall, cumulativeCall, traceCall, packetCall,
          resource, returned]
      · simpa [plan, resource] using Calls.cons (.booleans prefixCall)
          (.cons (.events cumulativeCall) (.cons (.events traceCall) (.cons (.packet packetCall) (.nil _))))
    | some r =>
      obtain ⟨s5, resourceCall, v5⟩ := law.booleans s4 r.prefix v4
      refine ⟨s5, ?_, v5, ?_⟩
      · simp [desc.prepared.bank.Buffers.reclaim, prefixCall, cumulativeCall, traceCall, packetCall,
          resource, resourceCall, returned]
      · simpa [plan, resource] using Calls.cons (.booleans prefixCall)
          (.cons (.events cumulativeCall) (.cons (.events traceCall)
            (.cons (.packet packetCall) (.cons (.booleans resourceCall) (.nil _)))))
  | some p =>
    obtain ⟨s5, viewCall, v5⟩ := law.booleans s4 p.view.prefix v4
    cases resource : outcome.resource with
    | none =>
      refine ⟨s5, ?_, v5, ?_⟩
      · simp [desc.prepared.bank.Buffers.reclaim, prefixCall, cumulativeCall, traceCall, packetCall,
          viewCall, resource, returned]
      · simpa [plan, resource] using Calls.cons (.booleans prefixCall)
          (.cons (.events cumulativeCall) (.cons (.events traceCall)
            (.cons (.packet packetCall) (.cons (.booleans viewCall) (.nil _)))))
    | some r =>
      obtain ⟨s6, resourceCall, v6⟩ := law.booleans s5 r.prefix v5
      refine ⟨s6, ?_, v6, ?_⟩
      · simp [desc.prepared.bank.Buffers.reclaim, prefixCall, cumulativeCall, traceCall, packetCall,
          viewCall, resource, resourceCall, returned]
      · simpa [plan, resource] using Calls.cons (.booleans prefixCall)
          (.cons (.events cumulativeCall) (.cons (.events traceCall) (.cons (.packet packetCall)
            (.cons (.booleans viewCall) (.cons (.booleans resourceCall) (.nil _))))))

theorem returned_empty (remaining : Bank.Buffers) (packet : Option desc.Packet)
    (resource : Option desc.State) (empty : remaining = Bank.emptyBuffers) :
    returned remaining packet resource = Bank.emptyBuffers := by
  subst remaining
  cases packet <;> cases resource <;> rfl

/-- Cancellation writes back the original store and the now-filled bank slot separately. -/
theorem cancel {R : Type} (retire : desc.prepared.bank.Retirement R)
    {Valid : R → Prop} (law : Primitives retire Valid) (value : desc.prepared.bank.Prepared)
    (packet : Option desc.Packet) (single : value.prepared.outcome.history.val = packet.toList)
    (storage : R) (valid : Valid storage) :
    ∃ next, desc.prepared.bank.bank_cancel_extraction_root retire value storage =
      ok (value, { value with home := some (returned value.remaining packet value.prepared.outcome.resource) }, next) ∧
      Valid next ∧ Calls retire storage
        (plan value.prepared.state value.prepared.trace value.prepared.outcome packet) next := by
  obtain ⟨next, call, retained, calls⟩ := reclaim retire law value.remaining value.prepared.state
    value.prepared.trace value.prepared.outcome packet single storage valid
  exact ⟨next, by simp [desc.prepared.bank.bank_cancel_extraction_root,
    desc.prepared.bank.Prepared.cancel_with, call], retained, calls⟩

theorem retire_receipt {R : Type} (retire : desc.prepared.bank.Retirement R)
    {Valid : R → Prop} (law : Primitives retire Valid) (value : desc.prepared.bank.Receipt)
    (packet : Option desc.Packet) (single : value.receipt.outcome.history.val = packet.toList)
    (storage : R) (valid : Valid storage) :
    ∃ next, desc.prepared.bank.bank_retire_extraction_root retire value storage =
      ok ({ value with home := some (returned value.remaining packet value.receipt.outcome.resource) }, next) ∧
      Valid next ∧ Calls retire storage
        (plan value.receipt.retired_state value.receipt.retired_trace value.receipt.outcome packet) next := by
  obtain ⟨next, call, retained, calls⟩ := reclaim retire law value.remaining value.receipt.retired_state
    value.receipt.retired_trace value.receipt.outcome packet single storage valid
  exact ⟨next, by simp [desc.prepared.bank.bank_retire_extraction_root,
    desc.prepared.bank.Receipt.retire_with, call], retained, calls⟩

/-- The singleton premise comes from construction, not the general `Ready` judgment. -/
theorem factory_single (store : desc.Store) (wf : Wf store) (request : Request)
    (handle : desc.Handle) (limits : desc.prepared.Limits) (admission : desc.prepared.Admission)
    (buffers : Bank.Buffers) (empty : buffers = Bank.emptyBuffers)
    (admitted : desc.prepared.admit desc.prepared.bank.Error store request.program handle request.env limits =
      ok (.Ok admission)) :
    ∃ storage before prepared, ∃ packet : Option desc.Packet,
      desc.prepared.bank.bank_reservations_extraction_root admission buffers = ok storage ∧
      desc.prepared.bank.bank_factory_extraction_root store request.program handle request.env limits storage =
        ok (.Ok prepared, factoryWriteback store, Bank.atStage admission .Done) ∧
      prepared.store = store ∧ Ready prepared ⟨handle, before⟩ request ∧
      prepared.outcome.history.val = packet.toList ∧
      packet.isSome = prepared.outcome.resource.isSome := by
  obtain ⟨storage, before, prepared, checked, built, same, ready⟩ :=
    Bank.factory store wf request handle limits admission buffers empty admitted
  have entry : storage = Bank.atStage admission .Prefix := by
    rw [Bank.checked_entry admission buffers empty] at checked
    exact (Result.ok.inj checked).symm
  obtain ⟨materialized, call, attached, _⟩ := factory_success Bank.reserve store request.program handle
    request.env limits storage (Bank.atStage admission .Done) prepared (factoryWriteback store)
    (by simpa [desc.prepared.bank.bank_factory_extraction_root,
      desc.prepared.prepared_factory_extraction_root] using built)
  obtain ⟨origin, selected, _, _, _, image, _⟩ := materialize_success_invariant Bank.reserve Bank.contents
    store wf request.program handle request.env limits storage (Bank.atStage admission .Done)
    materialized (by simp [entry, Bank.Empty, Bank.atStage]) call
  have single : ∃ packet : Option desc.Packet, materialized.outcome.history.val = packet.toList ∧
      packet.isSome = materialized.outcome.resource.isSome := by
    cases tag : materialized.outcome.tag with
    | Fault => exact ⟨none, by simpa [tag] using image.history, by simp [image.resource, tag]⟩
    | Ok => exact ⟨some (receipt selected.step selected.bit origin materialized.state),
        by simpa [tag] using image.history, by simp [image.resource, tag]⟩
    | Refusal => exact ⟨some (receipt selected.step selected.bit origin materialized.state),
        by simpa [tag] using image.history, by simp [image.resource, tag]⟩
  obtain ⟨packet, history, resource⟩ := single
  exact ⟨storage, before, prepared, packet, checked, built, same, ready,
    by simpa [attached, attach] using history, by simpa [attached, attach] using resource⟩

def held (value : desc.prepared.bank.Prepared) (bounds : Bounds value.prepared) :
    desc.prepared.bank.Receipt :=
  ⟨retained value.prepared bounds, value.home, value.remaining⟩

/-- The bank callback only writes the bank borrow; the store has its own writeback. -/
theorem commit_eq (value : desc.prepared.bank.Prepared) (bounds : Bounds value.prepared) :
    desc.prepared.bank.bank_commit_extraction_root value =
      ok (held value bounds, (fun result => { value with home := result.home }),
        { value with prepared := { value.prepared with store := committed value.prepared } }) := by
  simp [desc.prepared.bank.bank_commit_extraction_root, desc.prepared.bank.Prepared.commit,
    Desc.Prepared.commit_eq value.prepared bounds, held]

/-- Retirement returns the bank borrow without changing the committed store or reviving authority. -/
theorem commit_retire {R : Type} (retire : desc.prepared.bank.Retirement R)
    {Valid : R → Prop} (law : Primitives retire Valid) (value : desc.prepared.bank.Prepared)
    {origin : Claim} {request : Request} (ready : Ready value.prepared origin request)
    (packet : Option desc.Packet) (single : value.prepared.outcome.history.val = packet.toList)
    (storage : R) (valid : Valid storage) :
    ∃ next,
      (do
        let (receipt, back, written) ← desc.prepared.bank.bank_commit_extraction_root value
        let (returnedReceipt, next) ← desc.prepared.bank.bank_retire_extraction_root retire receipt storage
        ok (written.prepared.store, (back returnedReceipt).home, next)) =
        ok (committed value.prepared,
          some (returned value.remaining packet value.prepared.outcome.resource), next) ∧
      Valid next ∧ Calls retire storage
        (plan origin.state value.prepared.store.trace value.prepared.outcome packet) next ∧
      desc.Store.run value.prepared.store request.program origin.handle request.env =
        ok (.Ok (value.prepared.outcome, (retained value.prepared ready.bounds).owner), committed value.prepared) ∧
      desc.Store.view (committed value.prepared) origin.handle = ok (.Err .Stale) := by
  obtain ⟨next, call, validNext, calls⟩ := retire_receipt retire law (held value ready.bounds)
    packet single storage valid
  refine ⟨next, ?_, validNext, ?_, ?_, ready.stale⟩
  · simp only [commit_eq value ready.bounds, bind_tc_ok]
    change (do
      let (receipt, next) ← desc.prepared.bank.bank_retire_extraction_root retire (held value ready.bounds) storage
      ok (committed value.prepared, receipt.home, next)) = _
    rw [call]
    rfl
  · change Calls retire storage (plan (retained value.prepared ready.bounds).retired_state
      value.prepared.store.trace value.prepared.outcome packet) next at calls
    rw [ready.retired_state] at calls
    exact calls
  · rw [← ready.correspondence, Desc.Prepared.commit_eq value.prepared ready.bounds]
    rfl

theorem returned_unused (remaining : Bank.Buffers) :
    (returned remaining none none).history = remaining.history ∧
      (returned remaining none none).view = remaining.view ∧
      (returned remaining none none).resource = remaining.resource := by
  exact ⟨rfl, rfl, rfl⟩

/-- A nonreturning primitive cannot be hidden by a successful logical contents projection. -/
theorem first_nonreturn {R : Type} (retire : desc.prepared.bank.Retirement R)
    (remaining : Bank.Buffers) (state : desc.State) (cumulative : alloc.vec.Vec desc.Event)
    (outcome : desc.Outcome) (storage : R)
    (diverges : retire.clear_booleans storage state.prefix = div) :
    desc.prepared.bank.Buffers.reclaim retire remaining state cumulative outcome storage = div := by
  simp [desc.prepared.bank.Buffers.reclaim, diverges]

/-- Counts primitive invocations; it is not a native time or work bound. -/
theorem plan_length (state : desc.State) (cumulative : alloc.vec.Vec desc.Event)
    (outcome : desc.Outcome) (packet : Option desc.Packet) :
    (plan state cumulative outcome packet).length =
      4 + packet.toList.length + outcome.resource.toList.length := by
  simp only [plan, List.length_append, List.length_cons, List.length_nil, List.length_map]

theorem plan_bound (state : desc.State) (cumulative : alloc.vec.Vec desc.Event)
    (outcome : desc.Outcome) (packet : Option desc.Packet) :
    (plan state cumulative outcome packet).length ≤ 6 := by
  rw [plan_length]
  cases packet <;> cases outcome.resource <;> simp

/-- Charges must describe the actual primitive transitions before this accounting lemma applies. -/
structure Charges {R : Type} (retire : desc.prepared.bank.Retirement R)
    (spent : R → Nat) (charge : Action → Nat) : Prop where
  step : ∀ {storage action next}, Call retire storage action next →
    spent next = spent storage + charge action

theorem Calls.charged {R : Type} {retire : desc.prepared.bank.Retirement R}
    {spent : R → Nat} {charge : Action → Nat} (costs : Charges retire spent charge)
    {storage actions next} (calls : Calls retire storage actions next) :
    spent next = spent storage + (actions.map charge).sum := by
  induction calls with
  | nil => simp
  | cons head tail ih => simp [ih, costs.step head, Nat.add_assoc]

theorem Calls.monotone {R : Type} {retire : desc.prepared.bank.Retirement R}
    {spent : R → Nat} {charge : Action → Nat} (costs : Charges retire spent charge)
    {storage actions next} (calls : Calls retire storage actions next) :
    spent storage ≤ spent next := by
  rw [calls.charged costs]
  omega

end Desc.Prepared.Retirement

/-- info: 'Desc.Prepared.Retirement.reclaim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Retirement.reclaim

/-- info: 'Desc.Prepared.Retirement.returned_empty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Retirement.returned_empty

/-- info: 'Desc.Prepared.Retirement.cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Retirement.cancel

/-- info: 'Desc.Prepared.Retirement.retire_receipt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Retirement.retire_receipt

/-- info: 'Desc.Prepared.Retirement.factory_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Retirement.factory_single

/-- info: 'Desc.Prepared.Retirement.commit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Retirement.commit_eq

/-- info: 'Desc.Prepared.Retirement.commit_retire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Retirement.commit_retire

/-- info: 'Desc.Prepared.Retirement.returned_unused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Retirement.returned_unused

/-- info: 'Desc.Prepared.Retirement.first_nonreturn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Retirement.first_nonreturn

/-- info: 'Desc.Prepared.Retirement.plan_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Retirement.plan_length

/-- info: 'Desc.Prepared.Retirement.plan_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Retirement.plan_bound

/-- info: 'Desc.Prepared.Retirement.Calls.charged' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Retirement.Calls.charged

/-- info: 'Desc.Prepared.Retirement.Calls.monotone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Retirement.Calls.monotone

/-- info: 'affectio.desc.prepared.bank.bank_cancel_extraction_root' depends on axioms: [propext] -/
#guard_msgs in
#print axioms affectio.desc.prepared.bank.bank_cancel_extraction_root

/-- info: 'affectio.desc.prepared.bank.bank_retire_extraction_root' depends on axioms: [propext] -/
#guard_msgs in
#print axioms affectio.desc.prepared.bank.bank_retire_extraction_root

/-- info: 'affectio.desc.prepared.bank.bank_commit_extraction_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectio.desc.prepared.bank.bank_commit_extraction_root
