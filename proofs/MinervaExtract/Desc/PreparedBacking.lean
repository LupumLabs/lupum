import Desc.PreparedBuffers

/-! Backing metadata and payload-space bounds. `owns` is an external native
ownership premise; numerical descriptors alone do not establish addressability.
Allocator acceptance, metadata, stack space, and work costs are separate. -/

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.Prepared.Backing

inductive Element where
  | booleans | events | packets | states | leases
  deriving DecidableEq

def element : Buffers.Shape → Element
  | .booleans _ => .booleans
  | .events _ => .events
  | .packets _ => .packets
  | .states _ => .states
  | .leases _ => .leases

def length : Buffers.Shape → Nat
  | .booleans n | .events n | .packets n | .states n | .leases n => n

structure Layout where
  size : Nat
  alignment : Nat
  size_positive : 0 < size
  alignment_power : ∃ power, alignment = 2 ^ power
  size_aligned : size % alignment = 0

/-- Actual target layouts and address/object bounds are supplied by the native bridge. -/
structure Platform where
  layout : Element → Layout
  objectLimit : Nat
  addressLimit : Nat

inductive Storage where
  | empty
  | allocated (address capacity : Nat) (address_positive : 0 < address)
      (capacity_positive : 0 < capacity)

def Storage.capacity : Storage → Nat
  | .empty => 0
  | .allocated _ capacity _ _ => capacity

structure Buffer where
  element : Element
  storage : Storage

def bytes (platform : Platform) (buffer : Buffer) : Nat :=
  buffer.storage.capacity * (platform.layout buffer.element).size

def Valid (platform : Platform) (buffer : Buffer) : Prop :=
  match buffer.storage with
  | .empty => True
  | .allocated address _ _ _ =>
    address % (platform.layout buffer.element).alignment = 0 ∧
      bytes platform buffer ≤ platform.objectLimit ∧
      address + bytes platform buffer ≤ platform.addressLimit

def Disjoint (platform : Platform) (left right : Buffer) : Prop :=
  match left.storage, right.storage with
  | .allocated a _ _ _, .allocated b _ _ _ =>
    a + bytes platform left ≤ b ∨ b + bytes platform right ≤ a
  | _, _ => True

def Supports (shape : Buffers.Shape) (buffer : Buffer) : Prop :=
  buffer.element = element shape ∧ length shape ≤ buffer.storage.capacity

def payloadBytes (platform : Platform) (buffers : List Buffer) : Nat :=
  (buffers.map (bytes platform)).sum

/-- Native ownership is supplied once per allocation, including all retained frames. -/
structure Realizes (platform : Platform) (owns : Storage → Prop)
    (shapes : List Buffers.Shape) (buffers : List Buffer) : Prop where
  contents : List.Forall₂ Supports shapes buffers
  valid : ∀ buffer ∈ buffers, Valid platform buffer
  ownership : ∀ buffer ∈ buffers, owns buffer.storage
  exclusive : buffers.Pairwise (Disjoint platform)

theorem supports_bytes {platform : Platform} {shape : Buffers.Shape} {buffer : Buffer}
    (fits : Supports shape buffer) :
    length shape * (platform.layout (element shape)).size ≤ bytes platform buffer := by
  simpa [bytes, fits.1] using Nat.mul_le_mul_right (platform.layout (element shape)).size fits.2

theorem payloadBytes_append (platform : Platform) (left right : List Buffer) :
    payloadBytes platform (left ++ right) = payloadBytes platform left + payloadBytes platform right := by
  simp [payloadBytes]

theorem Realizes.append {platform : Platform} {owns : Storage → Prop}
    {leftShapes rightShapes : List Buffers.Shape} {left right : List Buffer}
    (first : Realizes platform owns leftShapes left)
    (second : Realizes platform owns rightShapes right)
    (separate : ∀ a ∈ left, ∀ b ∈ right, Disjoint platform a b) :
    Realizes platform owns (leftShapes ++ rightShapes) (left ++ right) := by
  refine ⟨List.rel_append first.contents second.contents, ?_, ?_, ?_⟩
  · intro buffer member
    rcases List.mem_append.mp member with member | member
    · exact first.valid buffer member
    · exact second.valid buffer member
  · intro buffer member
    rcases List.mem_append.mp member with member | member
    · exact first.ownership buffer member
    · exact second.ownership buffer member
  · exact List.pairwise_append.mpr ⟨first.exclusive, second.exclusive, separate⟩

theorem disjoint_symm {platform : Platform} {left right : Buffer}
    (separate : Disjoint platform left right) : Disjoint platform right left := by
  cases left with | mk leftKind leftStorage =>
    cases right with | mk rightKind rightStorage =>
      cases leftStorage <;> cases rightStorage <;> simp_all [Disjoint, or_comm]

theorem allocated_not_disjoint_self (platform : Platform) (kind : Element)
    (address capacity : Nat) (addressPositive : 0 < address) (capacityPositive : 0 < capacity) :
    ¬ Disjoint platform ⟨kind, .allocated address capacity addressPositive capacityPositive⟩
      ⟨kind, .allocated address capacity addressPositive capacityPositive⟩ := by
  have positive := Nat.mul_pos capacityPositive (platform.layout kind).size_positive
  simp only [Disjoint, bytes, Storage.capacity]
  omega

/-- Repartitioning changes the assignment of existing owners, not their total capacity. -/
theorem Realizes.repartition {platform : Platform} {owns : Storage → Prop}
    {before after : List Buffers.Shape} {buffers : List Buffer}
    (backed : Realizes platform owns before buffers) (move : after.Perm before) :
    ∃ reassigned, reassigned.Perm buffers ∧ Realizes platform owns after reassigned ∧
      payloadBytes platform reassigned = payloadBytes platform buffers := by
  obtain ⟨reassigned, contents, order⟩ := List.perm_comp_forall₂ move backed.contents
  refine ⟨reassigned, order, ⟨contents, ?_, ?_, ?_⟩, ?_⟩
  · intro buffer member
    exact backed.valid buffer (order.mem_iff.mp member)
  · intro buffer member
    exact backed.ownership buffer (order.mem_iff.mp member)
  · exact backed.exclusive.perm order.symm (fun h => disjoint_symm h)
  · exact (order.map (bytes platform)).sum_eq

/-- The returned factory value admits a capacity-compatible assignment of supplied backing.
Native execution must separately realize that assignment and its primitive contracts. -/
theorem factory_fit {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : ReservationContents reserve) (store : desc.Store) (wf : Wf store)
    (program : desc.Program) (handle : desc.Handle) (env : Slice Bool)
    (limits : desc.prepared.Limits) (storage next : R) (value : desc.prepared.Prepared)
    (back : core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store)
    (call : desc.prepared.prepared_factory_extraction_root reserve store program handle env
      limits storage = ok (.Ok value, back, next))
    (admission : desc.prepared.Admission)
    (admitted : desc.prepared.admit E store program handle env limits = ok (.Ok admission))
    {platform : Platform} {owns : Storage → Prop} {buffers : List Buffer}
    (backed : Realizes platform owns (Buffers.plan admission) buffers) :
    ∃ reassigned, reassigned.Perm buffers ∧ Realizes platform owns (Buffers.prepared value) reassigned ∧
      payloadBytes platform reassigned = payloadBytes platform buffers := by
  obtain ⟨_, actual, accepted, inventory⟩ :=
    Buffers.factory_inventory reserve law store wf program handle env limits storage next value back call
  have same : admission = actual := by simpa [admitted] using accepted
  subst actual
  exact backed.repartition inventory

/-- Capacity compatibility follows the generated commit, including an unchanged frame.
This does not identify the native allocation assigned to each returned field. -/
theorem commit_fit (value : desc.prepared.Prepared) (bounds : Bounds value)
    (result : desc.prepared.Receipt) (returned : desc.prepared.Prepared)
    (call : desc.prepared.prepared_commit_extraction_root value = ok (result, returned))
    (frame : List Buffers.Shape)
    {platform : Platform} {owns : Storage → Prop} {buffers : List Buffer}
    (backed : Realizes platform owns
      (Buffers.store value.store ++ Buffers.prepared value ++ frame) buffers) :
    ∃ reassigned, reassigned.Perm buffers ∧ Realizes platform owns
      (Buffers.store returned.store ++ Buffers.receipt result ++ frame) reassigned ∧
      payloadBytes platform reassigned = payloadBytes platform buffers :=
  backed.repartition ((Buffers.root_inventory value bounds result returned call).append_right frame)

/-- A provider's upper capacity policy is distinct from requested length. -/
def requestBytes (platform : Platform) (upper : Schedule.Request → Nat)
    (request : Schedule.Request) : Nat :=
  upper request * (platform.layout (element (Buffers.request_shape request))).size

def profile (platform : Platform) (upper : Schedule.Request → Nat)
    (admission : desc.prepared.Admission) : Nat :=
  ((Lengths.requests admission).map (requestBytes platform upper)).sum

def Bounded (upper : Schedule.Request → Nat) (request : Schedule.Request) (buffer : Buffer) : Prop :=
  Supports (Buffers.request_shape request) buffer ∧ buffer.storage.capacity ≤ upper request

theorem bounded_bytes {platform : Platform} {upper : Schedule.Request → Nat}
    {request : Schedule.Request} {buffer : Buffer} (bound : Bounded upper request buffer) :
    bytes platform buffer ≤ requestBytes platform upper request := by
  simpa [bytes, requestBytes, bound.1.1] using
    Nat.mul_le_mul_right (platform.layout (element (Buffers.request_shape request))).size bound.2

theorem bounded_payload {platform : Platform} {upper : Schedule.Request → Nat}
    {requests : List Schedule.Request} {buffers : List Buffer}
    (bounds : List.Forall₂ (Bounded upper) requests buffers) :
    payloadBytes platform buffers ≤ (requests.map (requestBytes platform upper)).sum := by
  induction bounds with
  | nil => simp [payloadBytes]
  | @cons request buffer requests buffers bound bounds ih =>
    simpa [payloadBytes] using Nat.add_le_add (bounded_bytes bound) ih

theorem profile_eq (platform : Platform) (upper : Schedule.Request → Nat)
    (admission : desc.prepared.Admission) :
    profile platform upper admission =
      (if Lengths.fault admission then 1 else 3) *
        requestBytes platform upper (.booleans admission.prefix_length) +
      requestBytes platform upper (.events admission.event_count) +
      (if Lengths.fault admission then 0 else requestBytes platform upper (.packets 1#usize)) +
      requestBytes platform upper (.events admission.trace_length) := by
  cases fault : Lengths.fault admission <;>
    simp [profile, Lengths.requests, Schedule.requests, fault, Nat.succ_mul,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- Incoming capacity is an explicit summand; request counts cannot bound it. -/
theorem framed_profile {platform : Platform} {upper : Schedule.Request → Nat}
    {admission : desc.prepared.Admission} {received : List Buffer}
    (bounds : List.Forall₂ (Bounded upper) (Lengths.requests admission) received)
    (frame : List Buffer) :
    payloadBytes platform (frame ++ received) ≤ payloadBytes platform frame + profile platform upper admission := by
  rw [payloadBytes_append]
  exact Nat.add_le_add_left (bounded_payload bounds) _

theorem empty_rejects_positive (shape : Buffers.Shape) (kind : Element)
    (positive : 0 < length shape) : ¬ Supports shape ⟨kind, .empty⟩ := by
  simp only [Supports, Storage.capacity]
  omega

/-- A zero logical length does not imply absence of retained backing. -/
theorem zero_length_can_retain (platform : Platform) (address capacity : Nat)
    (addressPositive : 0 < address) (capacityPositive : 0 < capacity) :
    let buffer : Buffer := ⟨.booleans, .allocated address capacity addressPositive capacityPositive⟩
    Supports (.booleans 0) buffer ∧ 0 < bytes platform buffer := by
  exact ⟨⟨rfl, Nat.zero_le _⟩,
    Nat.mul_pos capacityPositive (platform.layout .booleans).size_positive⟩

theorem oversized_invalid {platform : Platform} {buffer : Buffer}
    (oversized : platform.objectLimit < bytes platform buffer) : ¬ Valid platform buffer := by
  cases buffer with | mk kind storage =>
    cases storage <;> simp_all [Valid, bytes, Storage.capacity]

/-- Sufficient requested capacity alone supplies no provider upper bound. -/
theorem overallocated_unbounded {upper : Schedule.Request → Nat}
    {request : Schedule.Request} {buffer : Buffer}
    (excess : upper request < buffer.storage.capacity) : ¬ Bounded upper request buffer := by
  simp only [Bounded]
  omega

theorem duplicate_allocation_rejected (platform : Platform) (owns : Storage → Prop)
    (shapes : List Buffers.Shape) (kind : Element) (address capacity : Nat)
    (addressPositive : 0 < address) (capacityPositive : 0 < capacity) :
    let buffer : Buffer := ⟨kind, .allocated address capacity addressPositive capacityPositive⟩
    ¬ Realizes platform owns shapes [buffer, buffer] := by
  intro buffer backed
  have separate : Disjoint platform buffer buffer := by
    simpa using (List.pairwise_cons.mp backed.exclusive).1 buffer (by simp)
  exact allocated_not_disjoint_self platform kind address capacity addressPositive capacityPositive separate

end Desc.Prepared.Backing

/-- info: 'Desc.Prepared.Backing.Element' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.Element
/-- info: 'Desc.Prepared.Backing.element' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.element
/-- info: 'Desc.Prepared.Backing.length' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.length
/-- info: 'Desc.Prepared.Backing.Layout' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.Layout
/-- info: 'Desc.Prepared.Backing.Platform' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.Platform
/-- info: 'Desc.Prepared.Backing.Storage' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.Storage
/-- info: 'Desc.Prepared.Backing.Storage.capacity' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.Storage.capacity
/-- info: 'Desc.Prepared.Backing.Buffer' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.Buffer
/-- info: 'Desc.Prepared.Backing.bytes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.bytes
/-- info: 'Desc.Prepared.Backing.Valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.Valid
/-- info: 'Desc.Prepared.Backing.Disjoint' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.Disjoint
/-- info: 'Desc.Prepared.Backing.Supports' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.Supports
/-- info: 'Desc.Prepared.Backing.payloadBytes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.payloadBytes
/-- info: 'Desc.Prepared.Backing.Realizes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.Realizes
/-- info: 'Desc.Prepared.Backing.supports_bytes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.supports_bytes
/-- info: 'Desc.Prepared.Backing.payloadBytes_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.payloadBytes_append
/-- info: 'Desc.Prepared.Backing.Realizes.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.Realizes.append
/-- info: 'Desc.Prepared.Backing.disjoint_symm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.disjoint_symm
/-- info: 'Desc.Prepared.Backing.allocated_not_disjoint_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.allocated_not_disjoint_self
/-- info: 'Desc.Prepared.Backing.Realizes.repartition' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.Realizes.repartition
/-- info: 'Desc.Prepared.Backing.factory_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.factory_fit
/-- info: 'Desc.Prepared.Backing.commit_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.commit_fit
/-- info: 'Desc.Prepared.Backing.requestBytes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.requestBytes
/-- info: 'Desc.Prepared.Backing.profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.profile
/-- info: 'Desc.Prepared.Backing.Bounded' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.Bounded
/-- info: 'Desc.Prepared.Backing.bounded_bytes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.bounded_bytes
/-- info: 'Desc.Prepared.Backing.bounded_payload' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.bounded_payload
/-- info: 'Desc.Prepared.Backing.profile_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.profile_eq
/-- info: 'Desc.Prepared.Backing.framed_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.framed_profile
/-- info: 'Desc.Prepared.Backing.empty_rejects_positive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.empty_rejects_positive
/-- info: 'Desc.Prepared.Backing.zero_length_can_retain' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.zero_length_can_retain
/-- info: 'Desc.Prepared.Backing.oversized_invalid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.oversized_invalid
/-- info: 'Desc.Prepared.Backing.overallocated_unbounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.overallocated_unbounded
/-- info: 'Desc.Prepared.Backing.duplicate_allocation_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Backing.duplicate_allocation_rejected
