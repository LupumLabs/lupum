import Desc.PreparedPlaces

/-! Payload interpretation for event-vector reads and in-place pushes.
Memory observes allocation payload bytes; descriptor and control effects are
separate. Native memory and decoding must realize this view. A returning write
gives its new element and byte footprint; prefix and frame preservation follow.
No execution relation, allocator, native decoder, or return guarantee is supplied. -/

open Aeneas Aeneas.Std Result WP
open affectio

namespace Desc.Prepared.Payload

abbrev Memory := Nat → Option (Fin 256)

/-- Decoding may ignore padding, but must match the actual target representation. -/
structure View (platform : Backing.Platform) where
  decode : (Fin (platform.layout .events).size → Option (Fin 256)) → Option desc.Event

def View.load {platform : Backing.Platform} (view : View platform)
    (memory : Memory) (address : Nat) : Option desc.Event :=
  view.decode (fun byte => memory (address + byte.val))

def Covers (platform : Backing.Platform) (buffer : Backing.Buffer) (byte : Nat) : Prop :=
  match buffer.storage with
  | .empty => False
  | .allocated address _ _ _ => address ≤ byte ∧ byte < address + Backing.bytes platform buffer

def Unchanged (platform : Backing.Platform) (before after : Memory)
    (buffer : Backing.Buffer) : Prop :=
  ∀ byte, Covers platform buffer byte → after byte = before byte

/-- All bytes outside the written element survive, including uninitialized padding. -/
structure Write {platform : Backing.Platform} (view : View platform)
    (before after : Memory) (address : Nat) (value : desc.Event) : Prop where
  value : view.load after address = some value
  outside : ∀ byte, byte < address ∨ address + (platform.layout .events).size ≤ byte →
    after byte = before byte

def Appends {platform : Backing.Platform} (view : View platform)
    (before after : Memory) (v : Places.Vector) (value : desc.Event) : Prop :=
  match v.storage with
  | .empty => False
  | .allocated base _ _ _ =>
      Write view before after (base + v.values.val.length * (platform.layout .events).size) value

def Stored {platform : Backing.Platform} (view : View platform)
    (memory : Memory) (v : Places.Vector) : Prop :=
  match v.storage with
  | .empty => v.values.val = []
  | .allocated address _ _ _ => ∀ i, (within : i < v.values.val.length) →
      view.load memory (address + i * (platform.layout .events).size) = some v.values.val[i]

def HeapStored {platform : Backing.Platform} (view : View platform)
    (memory : Memory) (heap : Places.Heap) : Prop :=
  ∀ place v, heap place = some v → Stored view memory v

theorem Stored.values_unique {platform : Backing.Platform} {view : View platform}
    {memory : Memory} {left right : Places.Vector}
    (first : Stored view memory left) (second : Stored view memory right)
    (storage : left.storage = right.storage)
    (length : left.values.val.length = right.values.val.length) : left.values = right.values := by
  apply Subtype.ext
  apply List.ext_getElem length
  intro i within other
  cases backed : left.storage with
  | empty =>
    have fits := left.fits
    simp only [backed, Backing.Storage.capacity] at fits
    omega
  | allocated =>
    simp only [Stored, backed, ← storage] at first second
    exact Option.some.inj ((first i within).symm.trans (second i other))

theorem HeapStored.move {platform : Backing.Platform} {view : View platform}
    {memory : Memory} {heap : Places.Heap} (stored : HeapStored view memory heap)
    (source destination : Places.Place) :
    HeapStored view memory (Places.move heap source destination) := by
  intro place v present
  exact stored _ _ present

theorem HeapStored.replaceEmpty {platform : Backing.Platform} {view : View platform}
    {memory : Memory} {heap : Places.Heap} (stored : HeapStored view memory heap)
    (source destination : Places.Place) (identity : Nat) :
    HeapStored view memory (Places.replaceEmpty heap source destination identity) := by
  intro place v present
  by_cases same : place = source
  · subst place
    have empty : Places.Vector.empty identity = v := by simpa [Places.replaceEmpty] using present
    simp [← empty, Stored, Places.Vector.empty]
  · apply stored.move source destination
    simpa [Places.replaceEmpty, Function.update_of_ne same] using present

/-- A byte observation; initializedness needs the grounded source bound. -/
def Reads {platform : Backing.Platform} (view : View platform) (memory : Memory)
    (storage : Backing.Storage) (index : Nat) (value : desc.Event) : Prop :=
  match storage with
  | .empty => False
  | .allocated base capacity _ _ => index < capacity ∧
      view.load memory (base + index * (platform.layout .events).size) = some value

theorem Reads.unique {platform : Backing.Platform} {view : View platform} {memory : Memory}
    {storage : Backing.Storage} {index : Nat} {left right : desc.Event}
    (first : Reads view memory storage index left) (second : Reads view memory storage index right) :
    left = right := by
  cases storage with
  | empty => contradiction
  | allocated => exact Option.some.inj (first.2.symm.trans second.2)

theorem Write.load_disjoint {platform : Backing.Platform} {view : View platform}
    {before after : Memory} {address other : Nat} {value : desc.Event}
    (write : Write view before after address value)
    (disjoint : other + (platform.layout .events).size ≤ address ∨
      address + (platform.layout .events).size ≤ other) :
    view.load after other = view.load before other := by
  apply congrArg view.decode
  funext byte
  apply write.outside
  have within := byte.isLt
  rcases disjoint with left | right
  · left; omega
  · right; omega

theorem slot_bound (base index capacity size : Nat) (within : index < capacity) :
    base + index * size + size ≤ base + capacity * size := by
  have bound := Nat.mul_le_mul_right size (Nat.succ_le_of_lt within)
  simp only [Nat.succ_mul] at bound
  omega

theorem Write.frame {platform : Backing.Platform} {view : View platform}
    {before after : Memory} {base capacity index : Nat}
    {positive : 0 < base} {nonempty : 0 < capacity} {value : desc.Event}
    (write : Write view before after (base + index * (platform.layout .events).size) value)
    (within : index < capacity) (buffer : Backing.Buffer)
    (separate : Backing.Disjoint platform
      ⟨.events, .allocated base capacity positive nonempty⟩ buffer) :
    Unchanged platform before after buffer := by
  intro byte covered
  cases buffer with | mk kind storage =>
    cases storage with
    | empty => contradiction
    | allocated other room otherPositive roomPositive =>
      simp only [Covers, Backing.bytes, Backing.Storage.capacity] at covered
      simp only [Backing.Disjoint, Backing.bytes, Backing.Storage.capacity] at separate
      have bound := slot_bound base index capacity (platform.layout .events).size within
      apply write.outside
      rcases separate with left | right
      · right; omega
      · left; omega

theorem Stored.unchanged {platform : Backing.Platform} {view : View platform}
    {before after : Memory} {v : Places.Vector}
    (stored : Stored view before v) (same : Unchanged platform before after v.buffer) :
    Stored view after v := by
  cases storage : v.storage with
  | empty => simpa [Stored, storage] using stored
  | allocated base capacity positive nonempty =>
    simp only [Stored, storage] at stored ⊢
    intro i within
    rw [← stored i within]
    apply congrArg view.decode
    funext byte
    apply same
    have fits := v.fits
    simp only [storage, Backing.Storage.capacity] at fits
    have bound := slot_bound base i capacity (platform.layout .events).size (by omega)
    have offset := byte.isLt
    simp only [Covers, Places.Vector.buffer, storage, Backing.bytes, Backing.Storage.capacity]
    constructor <;> omega

/-- A grounded source view is read from its owner's initialized bytes. -/
theorem read {platform : Backing.Platform} {view : View platform}
    {memory : Memory} {heap : Places.Heap} {loan : Places.Loan}
    (stored : HeapStored view memory heap) (grounded : loan.Grounded heap)
    (source : Slice desc.Event) (borrowed : loan.values.val = source.val)
    (index : Usize) (within : index.val < source.val.length) :
    ∃ value, Reads view memory loan.storage index.val value ∧
      Slice.index_usize source index = ok value := by
  obtain ⟨owner, present, identity, storage, values⟩ := grounded
  have payload := stored _ _ present
  have contents : owner.values.val = source.val := (congrArg (fun v => v.val) values).trans borrowed
  obtain ⟨value, indexed, element⟩ := spec_imp_exists (Slice.index_usize_spec source index within)
  cases backed : owner.storage with
  | empty =>
    have fits := owner.fits
    simp only [backed, Backing.Storage.capacity, contents] at fits
    omega
  | allocated base capacity positive nonempty =>
    simp only [Stored, backed] at payload
    refine ⟨value, ?_, indexed⟩
    rw [← storage, backed]
    constructor
    · have fits := owner.fits
      simp only [backed, Backing.Storage.capacity, contents] at fits
      omega
    · simpa [contents, element] using payload index.val (by simpa [contents] using within)

theorem read_result {platform : Backing.Platform} {view : View platform}
    {memory : Memory} {heap : Places.Heap} {loan : Places.Loan} {value : desc.Event}
    (stored : HeapStored view memory heap) (grounded : loan.Grounded heap)
    (source : Slice desc.Event) (borrowed : loan.values.val = source.val)
    (index : Usize) (within : index.val < source.val.length)
    (observed : Reads view memory loan.storage index.val value) :
    Slice.index_usize source index = ok value := by
  obtain ⟨actual, loaded, indexed⟩ := read stored grounded source borrowed index within
  simpa [loaded.unique observed] using indexed

/-- A spare-capacity write derives the generated push and preserves the old prefix. -/
theorem push {platform : Backing.Platform} {view : View platform}
    {before after : Memory} (v : Places.Vector) (value : desc.Event)
    (stored : Stored view before v) (bounded : v.storage.capacity ≤ Usize.max)
    (room : v.values.val.length < v.storage.capacity)
    (effect : Appends view before after v value) :
    ∃ next : Places.Vector,
      alloc.vec.Vec.push v.values value = ok next.values ∧
      next.identity = v.identity ∧ next.storage = v.storage ∧
      next.values.val = v.values.val ++ [value] ∧ Stored view after next ∧
      ∀ buffer, Backing.Disjoint platform v.buffer buffer → Unchanged platform before after buffer := by
  obtain ⟨values, pushed, contents⟩ := vec_push v.values value (by omega)
  let next : Places.Vector := ⟨v.identity, v.storage, values, by
    simp only [contents, List.length_append, List.length_singleton]; omega⟩
  refine ⟨next, pushed, rfl, rfl, contents, ?_, ?_⟩
  · cases backing : v.storage with
    | empty => simp [backing, Backing.Storage.capacity] at room
    | allocated base capacity positive nonempty =>
      have write : Write view before after
          (base + v.values.val.length * (platform.layout .events).size) value := by
        simpa only [Appends, backing] using effect
      simp only [Stored, next, backing] at stored ⊢
      intro i within
      by_cases previous : i < v.values.val.length
      · have separated := slot_bound base i v.values.val.length (platform.layout .events).size previous
        rw [write.load_disjoint (Or.inl separated), stored i previous]
        simp [contents, List.getElem_append_left previous]
      · have last : i = v.values.val.length := by simp only [contents, List.length_append, List.length_singleton] at within; omega
        subst i
        simpa [contents] using write.value
  · intro buffer separate
    cases backing : v.storage with
    | empty => simp [backing, Backing.Storage.capacity] at room
    | allocated base capacity positive nonempty =>
      have write : Write view before after
          (base + v.values.val.length * (platform.layout .events).size) value := by
        simpa only [Appends, backing] using effect
      exact write.frame
        (by simpa [backing, Backing.Storage.capacity] using room) buffer
        (by simpa [Places.Vector.buffer, backing] using separate)

/-- The same write preserves every other owner, source loan, and retained buffer. -/
theorem push_at {platform : Backing.Platform} {view : View platform}
    {before after : Memory} {heap : Places.Heap}
    {frame : List Backing.Buffer} {loans : List Places.Loan}
    (valid : Places.Valid platform frame loans heap) (stored : HeapStored view before heap)
    (place : Places.Place) (v : Places.Vector) (present : heap place = some v)
    (free : ¬ Places.Pinned loans place) (value : desc.Event)
    (bounded : v.storage.capacity ≤ Usize.max) (room : v.values.val.length < v.storage.capacity)
    (effect : Appends view before after v value) :
    ∃ next : Places.Vector,
      alloc.vec.Vec.push v.values value = ok next.values ∧
      next.identity = v.identity ∧ next.storage = v.storage ∧
      next.values.val = v.values.val ++ [value] ∧
      Places.Valid platform frame loans (Function.update heap place (some next)) ∧
      HeapStored view after (Function.update heap place (some next)) ∧
      (∀ p owner, p ≠ place → heap p = some owner →
        Unchanged platform before after owner.buffer) ∧
      ∀ buffer ∈ frame, Unchanged platform before after buffer := by
  obtain ⟨next, call, identity, storage, contents, payload, preserved⟩ :=
    push v value (stored _ _ present) bounded room effect
  refine ⟨next, call, identity, storage, contents,
    Places.update_valid valid present free identity storage, ?_, ?_, ?_⟩
  · intro p owner located
    by_cases same : p = place
    · subst p
      have equal : next = owner := by simpa using located
      simpa [← equal] using payload
    · have old : heap p = some owner := by simpa [Function.update_of_ne same] using located
      exact (stored _ _ old).unchanged
        (preserved owner.buffer (valid.exclusive place p v owner (Ne.symm same) present old).2)
  · intro p owner different old
    exact preserved owner.buffer (valid.exclusive place p v owner (Ne.symm different) present old).2
  · intro buffer member
    exact preserved buffer (valid.framed place v present buffer member)

/-- Actual source bytes and one payload write determine the generated loop successor. -/
theorem iteration {platform : Backing.Platform} {view : View platform}
    {before after : Memory} {heap : Places.Heap}
    {frame : List Backing.Buffer} {loans : List Places.Loan}
    (valid : Places.Valid platform frame loans heap) (stored : HeapStored view before heap)
    (place : Places.Place) (v : Places.Vector) (present : heap place = some v)
    (free : ¬ Places.Pinned loans place) (source : Slice desc.Event)
    (loan : Places.Loan) (member : loan ∈ loans) (borrowed : loan.values.val = source.val)
    (index : Usize) (within : index.val < source.val.length) (value : desc.Event)
    (observed : Reads view before loan.storage index.val value)
    (bounded : v.storage.capacity ≤ Usize.max)
    (room : v.values.val.length + (source.val.length - index.val) ≤ v.storage.capacity)
    (effect : Appends view before after v value) :
    ∃ next : Places.Vector, ∃ offset : Usize,
      desc.prepared.append_copy_loop.body source v.values index = ok (.cont (next.values, offset)) ∧
      next.identity = v.identity ∧ next.storage = v.storage ∧
      next.values.val = v.values.val ++ [value] ∧ offset.val = index.val + 1 ∧
      next.values.val.length + (source.val.length - offset.val) ≤ v.storage.capacity ∧
      Places.Valid platform frame loans (Function.update heap place (some next)) ∧
      HeapStored view after (Function.update heap place (some next)) ∧
      (∀ p owner, p ≠ place → heap p = some owner →
        Unchanged platform before after owner.buffer) ∧
      ∀ buffer ∈ frame, Unchanged platform before after buffer := by
  have indexed := read_result stored (valid.loans loan member) source borrowed index within observed
  obtain ⟨next, pushed, identity, storage, contents, preserved, payload, owners, framed⟩ :=
    push_at valid stored place v present free value bounded (by omega) effect
  obtain ⟨offset, advanced, distance⟩ := spec_imp_exists
    (Usize.add_spec (x := index) (y := 1#usize) (by have := source.property; scalar_tac))
  have distance : offset.val = index.val + 1 := by simpa using distance
  refine ⟨next, offset, ?_, identity, storage, contents, distance, ?_, preserved, payload, owners, framed⟩
  · have test : index < Slice.len source := by simpa using within
    simp [desc.prepared.append_copy_loop.body, test, indexed, pushed, advanced]
  · simp only [contents, List.length_append, List.length_singleton, distance]
    omega

theorem missing_payload_rejected {platform : Backing.Platform} {view : View platform}
    {memory : Memory} {v : Places.Vector} {base capacity positive nonempty index}
    (storage : v.storage = .allocated base capacity positive nonempty)
    (within : index < v.values.val.length)
    (missing : view.load memory (base + index * (platform.layout .events).size) = none) :
    ¬ Stored view memory v := by
  intro stored
  simp only [Stored, storage] at stored
  have loaded := stored index within
  rw [missing] at loaded
  cases loaded

theorem changed_frame_rejected {platform : Backing.Platform} {view : View platform}
    {before after : Memory} {base capacity index positive nonempty value}
    (within : index < capacity) (buffer : Backing.Buffer)
    (separate : Backing.Disjoint platform
      ⟨.events, .allocated base capacity positive nonempty⟩ buffer)
    (byte : Nat) (covered : Covers platform buffer byte) (changed : after byte ≠ before byte) :
    ¬ Write view before after (base + index * (platform.layout .events).size) value := by
  intro write
  exact changed (write.frame within buffer separate byte covered)

theorem fixed_empty_push_rejected {before after : Places.Vector} {value : desc.Event}
    (empty : before.storage = .empty) (same : after.storage = before.storage)
    (appended : after.values.val = before.values.val ++ [value]) : False := by
  have fits := after.fits
  simp only [same, empty, Backing.Storage.capacity, appended,
    List.length_append, List.length_singleton] at fits
  omega

/-- A loan cannot keep describing the old whole vector after that owner's payload grows. -/
theorem borrowed_push_rejected {platform : Backing.Platform}
    {frame : List Backing.Buffer} {loans : List Places.Loan} {heap : Places.Heap}
    {place : Places.Place} {before after : Places.Vector} {value : desc.Event}
    (valid : Places.Valid platform frame loans heap) (present : heap place = some before)
    (pinned : Places.Pinned loans place) (appended : after.values.val = before.values.val ++ [value]) :
    ¬ Places.Valid platform frame loans (Function.update heap place (some after)) := by
  intro updated
  obtain ⟨loan, member, atPlace⟩ := pinned
  obtain ⟨old, located, _, _, oldValues⟩ := valid.loans loan member
  obtain ⟨next, arrived, _, _, nextValues⟩ := updated.loans loan member
  have oldOwner : old = before := Option.some.inj ((atPlace ▸ located).symm.trans present)
  have newOwner : after = next := by simpa [atPlace] using arrived
  have same : after.values = before.values := by
    rw [newOwner, nextValues, ← oldValues, oldOwner]
  have lengths := congrArg (fun v => v.val.length) same
  simp only [appended, List.length_append, List.length_singleton] at lengths
  omega

end Desc.Prepared.Payload


/-- info: 'Desc.Prepared.Payload.Memory' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.Memory

/-- info: 'Desc.Prepared.Payload.View' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.View

/-- info: 'Desc.Prepared.Payload.View.load' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.View.load

/-- info: 'Desc.Prepared.Payload.Covers' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.Covers

/-- info: 'Desc.Prepared.Payload.Unchanged' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.Unchanged

/-- info: 'Desc.Prepared.Payload.Write' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.Write

/-- info: 'Desc.Prepared.Payload.Appends' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.Appends

/-- info: 'Desc.Prepared.Payload.Stored' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.Stored

/-- info: 'Desc.Prepared.Payload.HeapStored' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.HeapStored

/-- info: 'Desc.Prepared.Payload.Stored.values_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.Stored.values_unique

/-- info: 'Desc.Prepared.Payload.HeapStored.move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.HeapStored.move

/-- info: 'Desc.Prepared.Payload.HeapStored.replaceEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.HeapStored.replaceEmpty

/-- info: 'Desc.Prepared.Payload.Reads' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.Reads

/-- info: 'Desc.Prepared.Payload.Reads.unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.Reads.unique

/-- info: 'Desc.Prepared.Payload.Write.load_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.Write.load_disjoint

/-- info: 'Desc.Prepared.Payload.slot_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.slot_bound

/-- info: 'Desc.Prepared.Payload.Write.frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.Write.frame

/-- info: 'Desc.Prepared.Payload.Stored.unchanged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.Stored.unchanged

/-- info: 'Desc.Prepared.Payload.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.read

/-- info: 'Desc.Prepared.Payload.read_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.read_result

/-- info: 'Desc.Prepared.Payload.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.push

/-- info: 'Desc.Prepared.Payload.push_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.push_at

/-- info: 'Desc.Prepared.Payload.iteration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.iteration

/-- info: 'Desc.Prepared.Payload.missing_payload_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.missing_payload_rejected

/-- info: 'Desc.Prepared.Payload.changed_frame_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.changed_frame_rejected

/-- info: 'Desc.Prepared.Payload.fixed_empty_push_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.fixed_empty_push_rejected

/-- info: 'Desc.Prepared.Payload.borrowed_push_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Payload.borrowed_push_rejected
