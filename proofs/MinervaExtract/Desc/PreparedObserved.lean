import Desc.PreparedPayload
import Desc.PreparedCumulativePlaces

/-! Descriptor and payload observations at returning operation cuts.
Snapshots contain metadata and bytes, without logical vector contents. The native
bridge must supply faithful observations and establish each operation's effects.
These laws derive the interpretation of the actual observed successor; they do
not define execution or establish native progress, permissions, or unwind coverage. -/

open Aeneas Aeneas.Std Result WP
open affectio

namespace Desc.Prepared.Observed

structure Descriptor where
  /-- Stable owner identity assigned by the observation bridge. -/
  identity : Nat
  storage : Backing.Storage
  length : Usize
  fits : length.val ≤ storage.capacity

def Descriptor.ofVector (v : Places.Vector) : Descriptor :=
  ⟨v.identity, v.storage, alloc.vec.Vec.len v.values, v.fits⟩

def Descriptor.empty (identity : Nat) : Descriptor :=
  Descriptor.ofVector (Places.Vector.empty identity)

abbrev Heap := Places.Place → Option Descriptor

structure Snapshot where
  descriptors : Heap
  memory : Payload.Memory

def project (heap : Places.Heap) : Heap :=
  fun place => (heap place).map Descriptor.ofVector

structure Matches {platform : Backing.Platform} (view : Payload.View platform)
    (snapshot : Snapshot) (heap : Places.Heap) : Prop where
  descriptors : snapshot.descriptors = project heap
  stored : Payload.HeapStored view snapshot.memory heap

theorem Matches.stable {platform : Backing.Platform} {view : Payload.View platform}
    {before after : Snapshot} {heap : Places.Heap} (matched : Matches view before heap)
    (descriptors : after.descriptors = before.descriptors) (memory : after.memory = before.memory) :
    Matches view after heap := by
  exact ⟨descriptors.trans matched.descriptors, memory ▸ matched.stored⟩

theorem project_update (heap : Places.Heap) (place : Places.Place) (v : Places.Vector) :
    project (Function.update heap place (some v)) =
      Function.update (project heap) place (some (Descriptor.ofVector v)) := by
  funext p
  by_cases same : p = place <;> simp [project, same]

theorem project_move (heap : Places.Heap) (source destination : Places.Place) :
    project (Places.move heap source destination) = project heap ∘ Equiv.swap source destination := rfl

theorem project_replaceEmpty (heap : Places.Heap) (source destination : Places.Place)
    (identity : Nat) :
    project (Places.replaceEmpty heap source destination identity) =
      Function.update (project heap ∘ Equiv.swap source destination) source
        (some (Descriptor.empty identity)) := by
  simp only [Places.replaceEmpty, project_update, project_move, Descriptor.empty]

/-- One snapshot cannot describe different initialized vectors at the same places. -/
theorem Matches.unique {platform : Backing.Platform} {view : Payload.View platform}
    {snapshot : Snapshot} {left right : Places.Heap}
    (first : Matches view snapshot left) (second : Matches view snapshot right) : left = right := by
  funext place
  have metadata := congrFun (first.descriptors.symm.trans second.descriptors) place
  cases a : left place with
  | none =>
    cases b : right place with
    | none => rfl
    | some w => simp [project, a, b] at metadata
  | some v =>
    cases b : right place with
    | none => simp [project, a, b] at metadata
    | some w =>
      have same : Descriptor.ofVector v = Descriptor.ofVector w := by
        simpa [project, a, b] using metadata
      have identity := congrArg Descriptor.identity same
      have storage := congrArg Descriptor.storage same
      have length := congrArg (fun d : Descriptor => d.length.val) same
      have values := (first.stored place v a).values_unique (second.stored place w b) storage length
      have equal : v = w := by
        cases v; cases w
        simp_all [Descriptor.ofVector]
      rw [equal]

/-- A returned push changes the length and one element window, retaining its descriptor. -/
def PushEffect {platform : Backing.Platform} (view : Payload.View platform)
    (before after : Snapshot) (place : Places.Place) (value : desc.Event) : Prop :=
  ∃ old next : Descriptor,
    before.descriptors place = some old ∧
    after.descriptors = Function.update before.descriptors place (some next) ∧
    next.identity = old.identity ∧ next.storage = old.storage ∧
    next.length.val = old.length.val + 1 ∧
    match old.storage with
    | .empty => False
    | .allocated base _ _ _ =>
        Payload.Write view before.memory after.memory
          (base + old.length.val * (platform.layout .events).size) value

theorem Matches.read {platform : Backing.Platform} {view : Payload.View platform}
    {snapshot : Snapshot} {heap : Places.Heap} {loan : Places.Loan} {value : desc.Event}
    (matched : Matches view snapshot heap) (grounded : loan.Grounded heap)
    (source : Slice desc.Event) (borrowed : loan.values.val = source.val)
    (index : Usize) (within : index.val < source.val.length)
    (observed : Payload.Reads view snapshot.memory loan.storage index.val value) :
    Slice.index_usize source index = ok value :=
  Payload.read_result matched.stored grounded source borrowed index within observed

theorem Matches.push {platform : Backing.Platform} {view : Payload.View platform}
    {before after : Snapshot} {heap : Places.Heap}
    {frame : List Backing.Buffer} {loans : List Places.Loan}
    (matched : Matches view before heap) (valid : Places.Valid platform frame loans heap)
    (place : Places.Place) (v : Places.Vector) (present : heap place = some v)
    (free : ¬ Places.Pinned loans place) (value : desc.Event)
    (bounded : v.storage.capacity ≤ Usize.max)
    (effect : PushEffect view before after place value) :
    ∃ next : Places.Vector,
      alloc.vec.Vec.push v.values value = ok next.values ∧
      next.identity = v.identity ∧ next.storage = v.storage ∧
      next.values.val = v.values.val ++ [value] ∧
      Matches view after (Function.update heap place (some next)) ∧
      Places.Valid platform frame loans (Function.update heap place (some next)) ∧
      (∀ p owner, p ≠ place → heap p = some owner →
        Payload.Unchanged platform before.memory after.memory owner.buffer) ∧
      ∀ buffer ∈ frame, Payload.Unchanged platform before.memory after.memory buffer := by
  obtain ⟨old, actual, located, updated, identity, storage, length, write⟩ := effect
  have actualOld : Descriptor.ofVector v = old := by
    simpa [matched.descriptors, project, present] using located
  subst old
  have room : v.values.val.length < v.storage.capacity := by
    have fits := actual.fits
    rw [length, storage] at fits
    change v.values.val.length + 1 ≤ v.storage.capacity at fits
    omega
  have append : Payload.Appends view before.memory after.memory v value := by
    cases backed : v.storage with
    | empty => simp [Descriptor.ofVector, backed] at write
    | allocated => simpa [Payload.Appends, Descriptor.ofVector, backed] using write
  obtain ⟨next, call, id, backed, contents, kept, payload, owners, framed⟩ :=
    Payload.push_at valid matched.stored place v present free value bounded room append
  have describes : Descriptor.ofVector next = actual := by
    have idEq : next.identity = actual.identity := id.trans identity.symm
    have storageEq : next.storage = actual.storage := backed.trans storage.symm
    have lengthEq : alloc.vec.Vec.len next.values = actual.length := by
      apply UScalar.eq_of_val_eq
      change next.values.val.length = actual.length.val
      rw [contents, List.length_append, List.length_singleton]
      exact length.symm
    cases actual
    simp_all [Descriptor.ofVector]
  refine ⟨next, call, id, backed, contents, ⟨?_, payload⟩, kept, owners, framed⟩
  rw [updated, matched.descriptors, project_update, describes]

/-- Metadata movement and stable bytes transport the entire interpreted owner. -/
theorem Matches.move {platform : Backing.Platform} {view : Payload.View platform}
    {before after : Snapshot} {heap : Places.Heap}
    (matched : Matches view before heap) (source destination : Places.Place)
    (descriptors : after.descriptors = before.descriptors ∘ Equiv.swap source destination)
    (memory : after.memory = before.memory) :
    Matches view after (Places.move heap source destination) := by
  refine ⟨?_, ?_⟩
  · rw [descriptors, matched.descriptors, project_move]
  · simpa [memory] using matched.stored.move source destination

theorem Matches.replaceEmpty {platform : Backing.Platform} {view : Payload.View platform}
    {before after : Snapshot} {heap : Places.Heap}
    (matched : Matches view before heap) (source destination : Places.Place) (identity : Nat)
    (descriptors : after.descriptors = Function.update
      (before.descriptors ∘ Equiv.swap source destination) source (some (Descriptor.empty identity)))
    (memory : after.memory = before.memory) :
    Matches view after (Places.replaceEmpty heap source destination identity) := by
  refine ⟨?_, ?_⟩
  · rw [descriptors, matched.descriptors, project_replaceEmpty]
  · simpa [memory] using matched.stored.replaceEmpty source destination identity

theorem Matches.iteration {platform : Backing.Platform} {view : Payload.View platform}
    {before after : Snapshot} {heap : Places.Heap}
    {frame : List Backing.Buffer} {loans : List Places.Loan}
    (matched : Matches view before heap) (valid : Places.Valid platform frame loans heap)
    (place : Places.Place) (v : Places.Vector) (present : heap place = some v)
    (free : ¬ Places.Pinned loans place) (source : Slice desc.Event)
    (loan : Places.Loan) (member : loan ∈ loans) (borrowed : loan.values.val = source.val)
    (index : Usize) (within : index.val < source.val.length) (value : desc.Event)
    (observed : Payload.Reads view before.memory loan.storage index.val value)
    (bounded : v.storage.capacity ≤ Usize.max)
    (room : v.values.val.length + (source.val.length - index.val) ≤ v.storage.capacity)
    (effect : PushEffect view before after place value) :
    ∃ next : Places.Vector, ∃ offset : Usize,
      desc.prepared.append_copy_loop.body source v.values index = ok (.cont (next.values, offset)) ∧
      next.identity = v.identity ∧ next.storage = v.storage ∧
      next.values.val = v.values.val ++ [value] ∧ offset.val = index.val + 1 ∧
      next.values.val.length + (source.val.length - offset.val) ≤ v.storage.capacity ∧
      Matches view after (Function.update heap place (some next)) ∧
      Places.Valid platform frame loans (Function.update heap place (some next)) ∧
      (∀ p owner, p ≠ place → heap p = some owner →
        Payload.Unchanged platform before.memory after.memory owner.buffer) ∧
      ∀ buffer ∈ frame, Payload.Unchanged platform before.memory after.memory buffer := by
  have indexed := matched.read (valid.loans loan member) source borrowed index within observed
  obtain ⟨next, pushed, identity, storage, contents, interpreted, kept, owners, framed⟩ :=
    matched.push valid place v present free value bounded effect
  obtain ⟨offset, advanced, distance⟩ := spec_imp_exists
    (Usize.add_spec (x := index) (y := 1#usize) (by have := source.property; scalar_tac))
  have distance : offset.val = index.val + 1 := by simpa using distance
  refine ⟨next, offset, ?_, identity, storage, contents, distance, ?_, interpreted, kept, owners, framed⟩
  · have test : index < Slice.len source := by simpa using within
    simp [desc.prepared.append_copy_loop.body, test, indexed, pushed, advanced]
  · simp only [contents, List.length_append, List.length_singleton, distance]
    omega

/-- The loop cursor is observed separately from allocation payload memory. -/
structure ScalarSnapshot where
  data : Snapshot
  index : Usize

def ScalarPushEffect {platform : Backing.Platform} (view : Payload.View platform)
    (before after : ScalarSnapshot) (place : Places.Place) (value : desc.Event) : Prop :=
  PushEffect view before.data after.data place value ∧ after.index = before.index

/-- Returned increment effects; execution and control correspondence are separate. -/
structure IncrementEffect (before after : ScalarSnapshot) : Prop where
  descriptors : after.data.descriptors = before.data.descriptors
  memory : after.data.memory = before.data.memory
  index : after.index.val = before.index.val + 1

/-- Keep the returned push world before interpreting the separate checked increment. -/
theorem Matches.scalar_iteration {platform : Backing.Platform} {view : Payload.View platform}
    {before pushed after : ScalarSnapshot} {heap : Places.Heap}
    {frame : List Backing.Buffer} {loans : List Places.Loan}
    (matched : Matches view before.data heap) (valid : Places.Valid platform frame loans heap)
    (place : Places.Place) (v : Places.Vector) (present : heap place = some v)
    (free : ¬ Places.Pinned loans place) (source : Slice desc.Event)
    (loan : Places.Loan) (member : loan ∈ loans) (borrowed : loan.values.val = source.val)
    (within : before.index.val < source.val.length) (value : desc.Event)
    (observed : Payload.Reads view before.data.memory loan.storage before.index.val value)
    (bounded : v.storage.capacity ≤ Usize.max)
    (room : v.values.val.length + (source.val.length - before.index.val) ≤ v.storage.capacity)
    (push : ScalarPushEffect view before pushed place value) (increment : IncrementEffect pushed after) :
    ∃ next : Places.Vector,
      desc.prepared.append_copy_loop.body source v.values before.index = ok (.cont (next.values, after.index)) ∧
      next.identity = v.identity ∧ next.storage = v.storage ∧
      next.values.val = v.values.val ++ [value] ∧ pushed.index = before.index ∧
      after.index.val = before.index.val + 1 ∧
      next.values.val.length + (source.val.length - after.index.val) ≤ v.storage.capacity ∧
      Matches view pushed.data (Function.update heap place (some next)) ∧
      Matches view after.data (Function.update heap place (some next)) ∧
      Places.Valid platform frame loans (Function.update heap place (some next)) ∧
      (∀ p owner, p ≠ place → heap p = some owner →
        Payload.Unchanged platform before.data.memory after.data.memory owner.buffer) ∧
      ∀ buffer ∈ frame, Payload.Unchanged platform before.data.memory after.data.memory buffer := by
  obtain ⟨next, offset, body, identity, storage, contents, advanced, remaining, atPush, kept, owners, framed⟩ :=
    matched.iteration valid place v present free source loan member borrowed before.index within value
      observed bounded room push.1
  have distance : after.index.val = before.index.val + 1 := by simpa [push.2] using increment.index
  have index : offset = after.index := UScalar.eq_of_val_eq (advanced.trans distance.symm)
  refine ⟨next, by simpa [index] using body, identity, storage, contents, push.2, distance,
    by simpa [index] using remaining, atPush, atPush.stable increment.descriptors increment.memory, kept,
    ?_, ?_⟩
  · simpa only [increment.memory] using owners
  · simpa only [increment.memory] using framed

theorem Matches.take {platform : Backing.Platform} {view : Payload.View platform}
    {before after : Snapshot} {heap : Places.Heap} {slots : NativeCumulative.Slots}
    {frame : List Backing.Buffer} {loans : List Places.Loan}
    {storage : Bank.Storage} {v : Places.Vector} {identity : Nat}
    (matched : Matches view before heap)
    (valid : Places.Valid platform (CumulativePlaces.remaining slots ++ frame) loans heap)
    (selected : CumulativePlaces.Selected storage slots heap v) (stage : storage.stage = .Cumulative)
    (ready : Places.Movable heap loans .cumulative .taken v) (fresh : Places.Fresh heap identity)
    (descriptors : after.descriptors = Function.update
      (before.descriptors ∘ Equiv.swap .cumulative .taken) .cumulative (some (Descriptor.empty identity)))
    (memory : after.memory = before.memory) :
    let next := Places.replaceEmpty heap .cumulative .taken identity
    Bank.reserve.events storage storage.trace_length = ok (.Ok v.values, Cumulative.successor storage) ∧
      Matches view after next ∧
      CumulativePlaces.Selected (Cumulative.successor storage) slots.taken next (Places.Vector.empty identity) ∧
      next .taken = some v ∧ v.storage = slots.cumulative ∧
      Places.Valid platform (CumulativePlaces.remaining slots.taken ++ frame) loans next := by
  obtain ⟨call, selected, taken, storage, kept, _⟩ :=
    CumulativePlaces.take valid selected stage ready fresh
  exact ⟨call, matched.replaceEmpty .cumulative .taken identity descriptors memory,
    selected, taken, storage, kept⟩

theorem Matches.handoff {platform : Backing.Platform} {view : Payload.View platform}
    {before after : Snapshot} {heap : Places.Heap}
    {frame : List Backing.Buffer} {loans : List Places.Loan} {v : Places.Vector}
    (matched : Matches view before heap) (valid : Places.Valid platform frame loans heap)
    (ready : Places.Movable heap loans .firstReturn .secondArgument v)
    (descriptors : after.descriptors = before.descriptors ∘ Equiv.swap .firstReturn .secondArgument)
    (memory : after.memory = before.memory) :
    let next := Places.move heap .firstReturn .secondArgument
    Matches view after next ∧ next .firstReturn = none ∧ next .secondArgument = some v ∧
      Places.Valid platform frame loans next ∧
      next .before = heap .before ∧ next .extra = heap .extra := by
  exact ⟨matched.move .firstReturn .secondArgument descriptors memory,
    CumulativePlaces.handoff valid ready⟩

theorem substituted_contents_rejected {platform : Backing.Platform} {view : Payload.View platform}
    {snapshot : Snapshot} {heap other : Places.Heap} {place : Places.Place}
    {actual wrong : Places.Vector} (matched : Matches view snapshot heap)
    (present : heap place = some actual) (replacement : other place = some wrong)
    (different : actual.values ≠ wrong.values) : ¬ Matches view snapshot other := by
  intro substituted
  have same := congrFun (matched.unique substituted) place
  rw [present, replacement] at same
  exact different (congrArg Places.Vector.values (Option.some.inj same))

theorem incorrect_length_rejected {platform : Backing.Platform} {view : Payload.View platform}
    {before after : Snapshot} {place : Places.Place} {value : desc.Event} {old next : Descriptor}
    (present : before.descriptors place = some old) (returned : after.descriptors place = some next)
    (wrong : next.length.val ≠ old.length.val + 1) : ¬ PushEffect view before after place value := by
  rintro ⟨actual, result, located, updated, _, _, length, _⟩
  have first : actual = old := Option.some.inj (located.symm.trans present)
  have last : result = next := by simpa [updated] using returned
  exact wrong (by simpa [first, last] using length)

theorem incorrect_backing_rejected {platform : Backing.Platform} {view : Payload.View platform}
    {before after : Snapshot} {place : Places.Place} {value : desc.Event} {old next : Descriptor}
    (present : before.descriptors place = some old) (returned : after.descriptors place = some next)
    (wrong : next.storage ≠ old.storage) : ¬ PushEffect view before after place value := by
  rintro ⟨actual, result, located, updated, _, storage, _, _⟩
  have first : actual = old := Option.some.inj (located.symm.trans present)
  have last : result = next := by simpa [updated] using returned
  exact wrong (by simpa [first, last] using storage)

theorem early_increment_rejected {platform : Backing.Platform} {view : Payload.View platform}
    {before after : ScalarSnapshot} {place : Places.Place} {value : desc.Event}
    (changed : after.index ≠ before.index) : ¬ ScalarPushEffect view before after place value :=
  fun push => changed push.2

/-- The returned push world cannot be reinterpreted as its pre-push heap. -/
theorem stale_heap_rejected {platform : Backing.Platform} {view : Payload.View platform}
    {before after : Snapshot} {heap : Places.Heap} {place : Places.Place} {value : desc.Event}
    (matched : Matches view before heap) (effect : PushEffect view before after place value) :
    ¬ Matches view after heap := by
  intro stale
  obtain ⟨old, next, present, updated, _, _, length, _⟩ := effect
  have same : after.descriptors place = some old := by
    rw [stale.descriptors, ← matched.descriptors]
    exact present
  have equal : next = old := by simpa [updated] using same
  rw [equal] at length
  omega

theorem stalled_increment_rejected {before after : ScalarSnapshot}
    (same : after.index = before.index) : ¬ IncrementEffect before after := by
  intro increment
  have advanced := increment.index
  rw [same] at advanced
  omega

end Desc.Prepared.Observed

/-- info: 'Desc.Prepared.Observed.Descriptor' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.Descriptor

/-- info: 'Desc.Prepared.Observed.Descriptor.ofVector' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.Descriptor.ofVector

/-- info: 'Desc.Prepared.Observed.Descriptor.empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.Descriptor.empty

/-- info: 'Desc.Prepared.Observed.Heap' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.Heap

/-- info: 'Desc.Prepared.Observed.Snapshot' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.Snapshot

/-- info: 'Desc.Prepared.Observed.project' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.project

/-- info: 'Desc.Prepared.Observed.Matches' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.Matches

/-- info: 'Desc.Prepared.Observed.Matches.stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.Matches.stable

/-- info: 'Desc.Prepared.Observed.project_update' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.project_update

/-- info: 'Desc.Prepared.Observed.project_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.project_move

/-- info: 'Desc.Prepared.Observed.project_replaceEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.project_replaceEmpty

/-- info: 'Desc.Prepared.Observed.Matches.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.Matches.unique

/-- info: 'Desc.Prepared.Observed.PushEffect' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.PushEffect

/-- info: 'Desc.Prepared.Observed.Matches.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.Matches.read

/-- info: 'Desc.Prepared.Observed.Matches.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.Matches.push

/-- info: 'Desc.Prepared.Observed.Matches.move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.Matches.move

/-- info: 'Desc.Prepared.Observed.Matches.replaceEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.Matches.replaceEmpty

/-- info: 'Desc.Prepared.Observed.Matches.iteration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.Matches.iteration

/-- info: 'Desc.Prepared.Observed.ScalarSnapshot' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.ScalarSnapshot

/-- info: 'Desc.Prepared.Observed.ScalarPushEffect' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.ScalarPushEffect

/-- info: 'Desc.Prepared.Observed.IncrementEffect' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.IncrementEffect

/-- info: 'Desc.Prepared.Observed.Matches.scalar_iteration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.Matches.scalar_iteration

/-- info: 'Desc.Prepared.Observed.Matches.take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.Matches.take

/-- info: 'Desc.Prepared.Observed.Matches.handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.Matches.handoff

/-- info: 'Desc.Prepared.Observed.substituted_contents_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.substituted_contents_rejected

/-- info: 'Desc.Prepared.Observed.incorrect_length_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.incorrect_length_rejected

/-- info: 'Desc.Prepared.Observed.incorrect_backing_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.incorrect_backing_rejected

/-- info: 'Desc.Prepared.Observed.early_increment_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.early_increment_rejected

/-- info: 'Desc.Prepared.Observed.stale_heap_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.stale_heap_rejected

/-- info: 'Desc.Prepared.Observed.stalled_increment_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Observed.stalled_increment_rejected
