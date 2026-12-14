import Desc.PreparedBacking

/-! Returning transitions for a preacquired typed pool. Native transfer and release
remain bridge premises; this inventory model does not charge allocator work. -/

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.Prepared.Pool

open Backing Schedule

structure Slot where
  request : Schedule.Request
  buffer : Buffer
  fits : Supports (Buffers.request_shape request) buffer

structure Snapshot where
  available : List Slot
  attempts : Nat
  supplied : Nat

def Snapshot.buffers (state : Snapshot) : List Buffer := state.available.map Slot.buffer

/-- Denial records the attempt without returning previously supplied slots. -/
def denied (state : Snapshot) : Snapshot := { state with attempts := state.attempts + 1 }

def accepted (state : Snapshot) (rest : List Slot) : Snapshot :=
  { available := rest, attempts := state.attempts + 1, supplied := state.supplied + 1 }

inductive Step : Snapshot → Attempt → Snapshot → List Buffer → Prop where
  | accept (state : Snapshot) (slot : Slot) (rest : List Slot)
      (head : state.available = slot :: rest) :
      Step state ⟨slot.request, true⟩ (accepted state rest) [slot.buffer]
  | deny (state : Snapshot) (request : Schedule.Request) :
      Step state ⟨request, false⟩ (denied state) []

/-- Indexed by both provider states: equal extracted vectors need not share backing. -/
structure NativeBacking (R : Type) where
  booleans : R → alloc.vec.Vec Bool → R → Storage → Prop
  events : R → alloc.vec.Vec desc.Event → R → Storage → Prop
  packets : R → alloc.vec.Vec desc.Packet → R → Storage → Prop

def Returned {T E : Type} (native : T → Storage → Prop) (request : Schedule.Request)
    (before after : Snapshot) (result : core.result.Result T E) : Prop :=
  match result with
  | .Ok value => ∃ slot rest, slot.request = request ∧ before.available = slot :: rest ∧
      after = accepted before rest ∧ native value slot.buffer.storage
  | .Err _ => after = denied before

/-- The native bridge must identify the returned allocation, not just sufficient capacity. -/
structure Law {R E : Type} (reserve : desc.prepared.Reservation R E)
    (snapshot : R → Snapshot) (native : NativeBacking R) : Prop where
  contents : ReservationContents reserve
  booleans : ∀ storage length result next,
    reserve.booleans storage length = ok (result, next) →
    Returned (fun value => native.booleans storage value next) (.booleans length)
      (snapshot storage) (snapshot next) result
  events : ∀ storage length result next,
    reserve.events storage length = ok (result, next) →
    Returned (fun value => native.events storage value next) (.events length)
      (snapshot storage) (snapshot next) result
  packets : ∀ storage length result next,
    reserve.packets storage length = ok (result, next) →
    Returned (fun value => native.packets storage value next) (.packets length)
      (snapshot storage) (snapshot next) result

theorem Returned.step {T E : Type} {native : T → Storage → Prop} {request before after}
    {result : core.result.Result T E} (returned : Returned native request before after result) :
    ∃ received, Step before (attempt request result) after received := by
  cases result with
  | Ok value =>
    obtain ⟨slot, rest, rfl, head, rfl, _⟩ := returned
    exact ⟨_, .accept before slot rest head⟩
  | Err error =>
    change after = denied before at returned
    subst after
    exact ⟨[], .deny before request⟩

theorem call_step {R E : Type} {reserve : desc.prepared.Reservation R E}
    {snapshot : R → Snapshot} {native : NativeBacking R} (law : Law reserve snapshot native)
    {storage step next} (call : Call reserve storage step next) :
    ∃ received, Step (snapshot storage) step (snapshot next) received := by
  cases call with
  | booleans call => exact (law.booleans _ _ _ _ call).step
  | events call => exact (law.events _ _ _ _ call).step
  | packets call => exact (law.packets _ _ _ _ call).step

/-- Tracks the actual provider snapshot; ownership and future acceptance require native evidence. -/
structure Transfer (before : Snapshot) (steps : List Attempt) (after : Snapshot)
    (received : List Buffer) : Prop where
  partition : before.buffers = received ++ after.buffers
  contents : List.Forall₂ (fun request => Supports (Buffers.request_shape request))
    (successfulRequests steps) received
  attempts : after.attempts = before.attempts + steps.length
  supplied : after.supplied = before.supplied + received.length

theorem Step.transfer {before step after received} (transition : Step before step after received) :
    Transfer before [step] after received := by
  cases transition with
  | accept slot rest head =>
    exact ⟨by simp [Snapshot.buffers, head, accepted],
      by simpa [successfulRequests] using List.Forall₂.cons slot.fits List.Forall₂.nil,
      rfl, by simp [accepted]⟩
  | deny request =>
    exact ⟨rfl, by simp [successfulRequests], rfl, by simp [denied]⟩

theorem Transfer.received_length {before steps after received}
    (transfer : Transfer before steps after received) :
    received.length = (successfulRequests steps).length := transfer.contents.length_eq.symm

theorem Transfer.denial_counts {before prior request after received}
    (transfer : Transfer before (Schedule.accepted prior ++ [⟨request, false⟩]) after received) :
    received.length = prior.length ∧ after.supplied = before.supplied + prior.length ∧
      after.attempts = before.attempts + prior.length + 1 := by
  have count := transfer.received_length
  rw [successfulRequests_denial] at count
  exact ⟨count, by rw [transfer.supplied, count],
    by simpa [Schedule.accepted, Nat.add_assoc] using transfer.attempts⟩

theorem Transfer.append {before first middle received second after supplied}
    (prior : Transfer before first middle received) (suffix : Transfer middle second after supplied) :
    Transfer before (first ++ second) after (received ++ supplied) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [prior.partition, suffix.partition, List.append_assoc]
  · rw [successfulRequests_append]
    exact List.rel_append prior.contents suffix.contents
  · simp [suffix.attempts, prior.attempts, Nat.add_assoc]
  · simp [suffix.supplied, prior.supplied, Nat.add_assoc]

theorem calls_transfer {R E : Type} {reserve : desc.prepared.Reservation R E}
    {snapshot : R → Snapshot} {native : NativeBacking R} (law : Law reserve snapshot native)
    {storage steps next} (calls : Calls reserve storage steps next) :
    ∃ received, Transfer (snapshot storage) steps (snapshot next) received := by
  induction calls with
  | nil storage => exact ⟨[], ⟨rfl, .nil, by simp, by simp⟩⟩
  | cons first tail ih =>
    obtain ⟨received, step⟩ := call_step law first
    obtain ⟨supplied, suffix⟩ := ih
    exact ⟨_, step.transfer.append suffix⟩

/-- Reservation-supplied buffers, remaining provider slots, and a retained frame. -/
structure World where
  provider : Snapshot
  construction : List Buffer
  frame : List Buffer

def World.live (world : World) : List Buffer :=
  world.construction ++ world.provider.buffers ++ world.frame

/-- Native release must realize this removal; it does not replenish the pool. -/
def cleanup (world : World) : World := { world with construction := [] }

theorem cleanup_idempotent (world : World) : cleanup (cleanup world) = cleanup world := rfl

theorem cleanup_preserves (world : World) :
    (cleanup world).provider = world.provider ∧ (cleanup world).frame = world.frame := ⟨rfl, rfl⟩

theorem cleanup_bytes (platform : Platform) (world : World) :
    payloadBytes platform world.live = payloadBytes platform world.construction +
      payloadBytes platform (cleanup world).live := by
  simp [World.live, cleanup, payloadBytes_append]

theorem Transfer.conservation {before steps after received}
    (transfer : Transfer before steps after received) (frame : List Buffer) :
    (World.mk after received frame).live = before.buffers ++ frame := by
  simp [World.live, transfer.partition]

/-- Residual spans remain valid and separate after removing construction-owned buffers. -/
theorem cleanup_inventory {platform : Platform} {owns : Storage → Prop}
    {world : World} {shapes : List Buffers.Shape}
    (backed : Realizes platform owns shapes world.live) :
    (∀ buffer ∈ (cleanup world).live, Valid platform buffer ∧ owns buffer.storage) ∧
      (cleanup world).live.Pairwise (Disjoint platform) := by
  have members : ∀ buffer ∈ (cleanup world).live, buffer ∈ world.live := by
    intro buffer member
    simp only [World.live, cleanup, List.nil_append, List.append_assoc] at member ⊢
    exact List.mem_append.mpr (Or.inr member)
  refine ⟨fun buffer member => ⟨backed.valid buffer (members buffer member),
    backed.ownership buffer (members buffer member)⟩, ?_⟩
  have separate := backed.exclusive
  rw [World.live, List.append_assoc] at separate
  simpa [World.live, cleanup] using (List.pairwise_append.mp separate).2.1

/-- A returning release preserves separate owners and withdraws ownership of retired storage.
Execution, allocator deallocation, and cost remain native obligations. -/
structure ReleaseLaw {W : Type} (platform : Platform) (owns : W → Storage → Prop)
    (release : W → List Buffer → W → Prop) : Prop where
  frame : ∀ before retired after kept, release before retired after →
    (retired ++ kept).Pairwise (Disjoint platform) →
    (∀ buffer ∈ retired ++ kept, owns before buffer.storage) →
    ∀ buffer ∈ kept, owns after buffer.storage
  retired : ∀ before retired after, release before retired after →
    ∀ buffer ∈ retired, buffer.storage ≠ .empty → ¬ owns after buffer.storage

theorem cleanup_native {W : Type} {platform : Platform} {owns : W → Storage → Prop}
    {release : W → List Buffer → W → Prop} (law : ReleaseLaw platform owns release)
    {before after : W} {world : World} {shapes : List Buffers.Shape}
    (backed : Realizes platform (owns before) shapes world.live)
    (released : release before world.construction after) :
    (∀ buffer ∈ (cleanup world).live, Valid platform buffer ∧ owns after buffer.storage) ∧
      (cleanup world).live.Pairwise (Disjoint platform) ∧
      (∀ buffer ∈ world.construction, buffer.storage ≠ .empty → ¬ owns after buffer.storage) := by
  have partition : world.live = world.construction ++ (cleanup world).live := by
    simp [World.live, cleanup]
  have remaining := law.frame before world.construction after (cleanup world).live released
    (partition ▸ backed.exclusive) (partition ▸ backed.ownership)
  obtain ⟨valid, separate⟩ := cleanup_inventory backed
  exact ⟨fun buffer member => ⟨(valid buffer member).1, remaining buffer member⟩,
    separate, law.retired before world.construction after released⟩

theorem denial_advances (state : Snapshot) (request : Schedule.Request) :
    Step state ⟨request, false⟩ (denied state) [] ∧
      (denied state).available = state.available ∧
      (denied state).supplied = state.supplied ∧ denied state ≠ state := by
  refine ⟨.deny state request, rfl, rfl, ?_⟩
  intro same
  have count := congrArg Snapshot.attempts same
  simp [denied] at count

theorem exhausted_cannot_supply (state : Snapshot) (empty : state.available = [])
    (request : Schedule.Request) (after : Snapshot) (received : List Buffer) :
    ¬ Step state ⟨request, true⟩ after received := by
  intro transition
  cases transition with
  | accept slot rest head => simp [empty] at head

/-- Zero-length requests consume their typed slot, even when it has no allocation. -/
theorem zero_request_consumes (state : Snapshot) (slot : Slot) (rest : List Slot)
    (request : slot.request = .booleans 0#usize) (head : state.available = slot :: rest) :
    Step state ⟨.booleans 0#usize, true⟩ (accepted state rest) [slot.buffer] ∧
      (accepted state rest).supplied = state.supplied + 1 := by
  exact ⟨request ▸ Step.accept state slot rest head, rfl⟩

/-- Error writeback and resource post-state are obtained from the same generated factory call. -/
theorem factory_error {R E : Type} (reserve : desc.prepared.Reservation R E)
    (snapshot : R → Snapshot) (native : NativeBacking R) (law : Law reserve snapshot native)
    (store : desc.Store) (program : desc.Program) (handle : desc.Handle) (env : Slice Bool)
    (limits : desc.prepared.Limits) (storage next : R) (error : desc.prepared.PrepareError E)
    (back : core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store)
    (call : desc.prepared.prepared_factory_extraction_root reserve store program handle env
      limits storage = ok (.Err error, back, next)) (frame : List Buffer) :
    ∃ steps received, Calls reserve storage steps next ∧
      Path (desc.prepared.admit E store program handle env limits) (.Err error) steps ∧
      Transfer (snapshot storage) steps (snapshot next) received ∧
      (∀ result, back result = store) ∧
      (cleanup ⟨snapshot next, received, frame⟩).live = (snapshot next).buffers ++ frame ∧
      (snapshot storage).buffers ++ frame = received ++ (snapshot next).buffers ++ frame := by
  obtain ⟨construction, writeback⟩ := Desc.Prepared.factory_error reserve store program handle env
    limits storage next error back call
  obtain ⟨steps, calls, path⟩ := materialize_path reserve store program handle env limits
    storage next (.Err error) construction
  obtain ⟨received, transfer⟩ := calls_transfer law calls
  exact ⟨steps, received, calls, path, transfer, writeback, rfl, by rw [transfer.partition]⟩

/-- Successful construction accounts for supplied buffers beside the actual provider remainder. -/
theorem factory_success {R E : Type} (reserve : desc.prepared.Reservation R E)
    (snapshot : R → Snapshot) (native : NativeBacking R) (law : Law reserve snapshot native)
    (store : desc.Store) (program : desc.Program) (handle : desc.Handle) (env : Slice Bool)
    (limits : desc.prepared.Limits) (storage next : R) (value : desc.prepared.Prepared)
    (back : core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store)
    (call : desc.prepared.prepared_factory_extraction_root reserve store program handle env
      limits storage = ok (.Ok value, back, next)) (frame : List Buffer) :
    ∃ steps received ready, Calls reserve storage steps next ∧
      Path (desc.prepared.admit E store program handle env limits) (.Ok ready) steps ∧
      value = attach store ready ∧
      Transfer (snapshot storage) steps (snapshot next) received ∧
      (World.mk (snapshot next) received frame).live = (snapshot storage).buffers ++ frame := by
  obtain ⟨ready, construction, same, _⟩ := Desc.Prepared.factory_success reserve store program handle env
    limits storage next value back call
  obtain ⟨steps, calls, path⟩ := materialize_path reserve store program handle env limits
    storage next (.Ok ready) construction
  obtain ⟨received, transfer⟩ := calls_transfer law calls
  exact ⟨steps, received, ready, calls, path, same, transfer, transfer.conservation frame⟩

end Desc.Prepared.Pool

/-- info: 'Desc.Prepared.Pool.Slot' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.Slot
/-- info: 'Desc.Prepared.Pool.Snapshot' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.Snapshot
/-- info: 'Desc.Prepared.Pool.Snapshot.buffers' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.Snapshot.buffers
/-- info: 'Desc.Prepared.Pool.denied' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.denied
/-- info: 'Desc.Prepared.Pool.accepted' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.accepted
/-- info: 'Desc.Prepared.Pool.Step' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.Step
/-- info: 'Desc.Prepared.Pool.NativeBacking' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.NativeBacking
/-- info: 'Desc.Prepared.Pool.Returned' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.Returned
/-- info: 'Desc.Prepared.Pool.Law' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.Law
/-- info: 'Desc.Prepared.Pool.Returned.step' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.Returned.step
/-- info: 'Desc.Prepared.Pool.call_step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.call_step
/-- info: 'Desc.Prepared.Pool.Transfer' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.Transfer
/-- info: 'Desc.Prepared.Pool.Step.transfer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.Step.transfer
/-- info: 'Desc.Prepared.Pool.Transfer.append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.Transfer.append
/-- info: 'Desc.Prepared.Pool.calls_transfer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.calls_transfer
/-- info: 'Desc.Prepared.Pool.World' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.World
/-- info: 'Desc.Prepared.Pool.World.live' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.World.live
/-- info: 'Desc.Prepared.Pool.cleanup' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.cleanup
/-- info: 'Desc.Prepared.Pool.cleanup_idempotent' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.cleanup_idempotent
/-- info: 'Desc.Prepared.Pool.cleanup_preserves' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.cleanup_preserves
/-- info: 'Desc.Prepared.Pool.cleanup_bytes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.cleanup_bytes
/-- info: 'Desc.Prepared.Pool.Transfer.conservation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.Transfer.conservation
/-- info: 'Desc.Prepared.Pool.cleanup_inventory' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.cleanup_inventory
/-- info: 'Desc.Prepared.Pool.ReleaseLaw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.ReleaseLaw
/-- info: 'Desc.Prepared.Pool.cleanup_native' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.cleanup_native
/-- info: 'Desc.Prepared.Pool.denial_advances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.denial_advances
/-- info: 'Desc.Prepared.Pool.exhausted_cannot_supply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.exhausted_cannot_supply
/-- info: 'Desc.Prepared.Pool.zero_request_consumes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.zero_request_consumes
/-- info: 'Desc.Prepared.Pool.factory_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.factory_error
/-- info: 'Desc.Prepared.Pool.factory_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.factory_success

/-- info: 'Desc.Prepared.Pool.Transfer.received_length' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.Transfer.received_length
/-- info: 'Desc.Prepared.Pool.Transfer.denial_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Pool.Transfer.denial_counts
