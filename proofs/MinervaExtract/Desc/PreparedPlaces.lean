import Desc.PreparedBacking

/-! Descriptor transfers at the cumulative helper's cuts. A live allocation-free
vector differs from a moved-out place. Layout, separation, and grounded source
views are preserved; native ownership, payload addressability, frame realization,
and the interpretation of native moves remain external obligations. -/

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.Prepared.Places

inductive Place where
  | cumulative | taken | firstArgument | firstReturn | secondArgument | secondReturn | returned
  | before | extra
  deriving DecidableEq

/-- Identity belongs to the live descriptor, independently of allocated backing. -/
structure Vector where
  identity : Nat
  storage : Backing.Storage
  values : alloc.vec.Vec desc.Event
  fits : values.val.length ≤ storage.capacity

def Vector.buffer (v : Vector) : Backing.Buffer :=
  ⟨.events, v.storage⟩

def Vector.empty (identity : Nat) : Vector :=
  ⟨identity, .empty, alloc.vec.Vec.new desc.Event, by simp [Backing.Storage.capacity]⟩

abbrev Heap := Place → Option Vector

/-- An immutable source view is grounded in its owner; it is not an additional owner. -/
structure Loan where
  place : Place
  identity : Nat
  storage : Backing.Storage
  values : alloc.vec.Vec desc.Event

def Loan.Grounded (loan : Loan) (heap : Heap) : Prop :=
  ∃ v, heap loan.place = some v ∧ v.identity = loan.identity ∧
    v.storage = loan.storage ∧ v.values = loan.values

def Pinned (loans : List Loan) (place : Place) : Prop :=
  ∃ loan ∈ loans, loan.place = place

structure Valid (platform : Backing.Platform)
    (frame : List Backing.Buffer) (loans : List Loan) (heap : Heap) : Prop where
  layout : ∀ p v, heap p = some v → Backing.Valid platform v.buffer
  exclusive : ∀ p q v w, p ≠ q → heap p = some v → heap q = some w →
    v.identity ≠ w.identity ∧ Backing.Disjoint platform v.buffer w.buffer
  framed : ∀ p v, heap p = some v → ∀ b ∈ frame, Backing.Disjoint platform v.buffer b
  loans : ∀ loan ∈ loans, loan.Grounded heap

/-- Swapping with a vacant destination implements a consuming descriptor move. -/
def move (heap : Heap) (source destination : Place) : Heap :=
  heap ∘ Equiv.swap source destination

theorem move_source (heap : Heap) (source destination : Place)
    (vacant : heap destination = none) : move heap source destination source = none := by
  simpa [move] using vacant

theorem move_destination (heap : Heap) (source destination : Place) :
    move heap source destination destination = heap source := by simp [move]

theorem move_other (heap : Heap) (source destination place : Place)
    (notSource : place ≠ source) (notDestination : place ≠ destination) :
    move heap source destination place = heap place := by
  simp [move, Equiv.swap_apply_of_ne_of_ne notSource notDestination]

theorem move_valid {platform : Backing.Platform}
    {frame : List Backing.Buffer} {loans : List Loan} {heap : Heap}
    (valid : Valid platform frame loans heap) (source destination : Place)
    (sourceFree : ¬ Pinned loans source) (destinationFree : ¬ Pinned loans destination) :
    Valid platform frame loans (move heap source destination) := by
  constructor
  · intro p v present
    exact valid.layout _ _ present
  · intro p q v w different first second
    apply valid.exclusive _ _ v w _ first second
    exact fun same => different ((Equiv.swap source destination).injective same)
  · intro p v present
    exact valid.framed _ _ present
  · intro loan member
    obtain ⟨v, present, identity, storage, values⟩ := valid.loans loan member
    refine ⟨v, ?_, identity, storage, values⟩
    rw [move_other]
    · exact present
    · exact fun same => sourceFree ⟨loan, member, same⟩
    · exact fun same => destinationFree ⟨loan, member, same⟩

/-- A move is admitted only for the actual source owner and a vacant, unborrowed target. -/
structure Movable (heap : Heap) (loans : List Loan)
    (source destination : Place) (v : Vector) : Prop where
  present : heap source = some v
  vacant : heap destination = none
  sourceFree : ¬ Pinned loans source
  destinationFree : ¬ Pinned loans destination

theorem Movable.distinct {heap : Heap} {loans : List Loan}
    {source destination : Place} {v : Vector} (ready : Movable heap loans source destination v) :
    source ≠ destination := by
  intro same
  have impossible := ready.present.symm.trans (same ▸ ready.vacant)
  cases impossible

theorem move_transfer {platform : Backing.Platform}
    {frame : List Backing.Buffer} {loans : List Loan} {heap : Heap}
    {source destination : Place} {v : Vector}
    (valid : Valid platform frame loans heap) (ready : Movable heap loans source destination v) :
    Valid platform frame loans (move heap source destination) ∧
      move heap source destination source = none ∧
      move heap source destination destination = some v ∧
      ∀ p, p ≠ source → p ≠ destination → move heap source destination p = heap p := by
  exact ⟨move_valid valid source destination ready.sourceFree ready.destinationFree,
    move_source heap source destination ready.vacant,
    (move_destination heap source destination).trans ready.present,
    move_other heap source destination⟩

def Fresh (heap : Heap) (identity : Nat) : Prop :=
  ∀ p v, heap p = some v → v.identity ≠ identity

/-- Updating an unborrowed payload retains its descriptor and allocation. -/
theorem update_valid {platform : Backing.Platform}
    {frame : List Backing.Buffer} {loans : List Loan} {heap : Heap}
    {place : Place} {before after : Vector}
    (valid : Valid platform frame loans heap) (present : heap place = some before)
    (free : ¬ Pinned loans place) (identity : after.identity = before.identity)
    (storage : after.storage = before.storage) :
    Valid platform frame loans (Function.update heap place (some after)) := by
  have buffer : after.buffer = before.buffer := by simp [Vector.buffer, storage]
  constructor
  · intro p v located
    by_cases same : p = place
    · subst p
      have equal : after = v := by simpa using located
      subst v
      simpa [buffer] using valid.layout place before present
    · exact valid.layout p v (by simpa [Function.update_of_ne same] using located)
  · intro p q v w different first second
    by_cases left : p = place
    · subst p
      have equal : after = v := by simpa using first
      subst v
      have old : heap q = some w := by
        simpa [Function.update_of_ne (Ne.symm different)] using second
      simpa [identity, buffer] using valid.exclusive place q before w different present old
    · have oldFirst : heap p = some v := by simpa [Function.update_of_ne left] using first
      by_cases right : q = place
      · subst q
        have equal : after = w := by simpa using second
        subst w
        simpa [identity, buffer] using valid.exclusive p place v before different oldFirst present
      · exact valid.exclusive p q v w different oldFirst
          (by simpa [Function.update_of_ne right] using second)
  · intro p v located b member
    by_cases same : p = place
    · subst p
      have equal : after = v := by simpa using located
      subst v
      simpa [buffer] using valid.framed place before present b member
    · exact valid.framed p v (by simpa [Function.update_of_ne same] using located) b member
  · intro loan member
    obtain ⟨v, located, id, backed, values⟩ := valid.loans loan member
    have different : loan.place ≠ place := fun same => free ⟨loan, member, same⟩
    exact ⟨v, by simpa [Function.update_of_ne different] using located, id, backed, values⟩

/-- `mem::replace` leaves a live empty descriptor, not a moved-out bank field. -/
def replaceEmpty (heap : Heap) (source destination : Place)
    (identity : Nat) : Heap :=
  Function.update (move heap source destination) source (some (Vector.empty identity))

theorem replaceEmpty_valid {platform : Backing.Platform}
    {frame : List Backing.Buffer} {loans : List Loan} {heap : Heap}
    {source destination : Place} {v : Vector} {identity : Nat}
    (valid : Valid platform frame loans heap) (ready : Movable heap loans source destination v)
    (fresh : Fresh heap identity) :
    Valid platform frame loans (replaceEmpty heap source destination identity) := by
  have moved := move_valid valid source destination ready.sourceFree ready.destinationFree
  constructor
  · intro p w present
    by_cases atSource : p = source
    · subst p
      have same : Vector.empty identity = w := by simpa [replaceEmpty] using present
      subst w
      trivial
    · have old : move heap source destination p = some w := by
        simpa [replaceEmpty, Function.update_of_ne atSource] using present
      exact moved.layout _ _ old
  · intro p q a b different first second
    by_cases atSource : p = source
    · subst p
      have same : Vector.empty identity = a := by simpa [replaceEmpty] using first
      subst a
      have old : move heap source destination q = some b := by
        simpa [replaceEmpty, Function.update_of_ne (Ne.symm different)] using second
      exact ⟨Ne.symm (fresh _ _ old), trivial⟩
    · have oldFirst : move heap source destination p = some a := by
        simpa [replaceEmpty, Function.update_of_ne atSource] using first
      by_cases atOtherSource : q = source
      · subst q
        have same : Vector.empty identity = b := by simpa [replaceEmpty] using second
        subst b
        refine ⟨fresh _ _ oldFirst, ?_⟩
        exact Backing.disjoint_symm (by trivial)
      · have oldSecond : move heap source destination q = some b := by
          simpa [replaceEmpty, Function.update_of_ne atOtherSource] using second
        exact moved.exclusive _ _ _ _ different oldFirst oldSecond
  · intro p w present b member
    by_cases atSource : p = source
    · subst p
      have same : Vector.empty identity = w := by simpa [replaceEmpty] using present
      subst w
      trivial
    · have old : move heap source destination p = some w := by
        simpa [replaceEmpty, Function.update_of_ne atSource] using present
      exact moved.framed _ _ old b member
  · intro loan member
    obtain ⟨w, present, sameIdentity, sameStorage, sameValues⟩ := moved.loans loan member
    refine ⟨w, ?_, sameIdentity, sameStorage, sameValues⟩
    have different : loan.place ≠ source := fun same => ready.sourceFree ⟨loan, member, same⟩
    simpa [replaceEmpty, Function.update_of_ne different] using present

theorem replaceEmpty_transfer {heap : Heap} {loans : List Loan}
    {source destination : Place} {v : Vector} (ready : Movable heap loans source destination v)
    (identity : Nat) :
    replaceEmpty heap source destination identity source = some (Vector.empty identity) ∧
      replaceEmpty heap source destination identity destination = some v ∧
      ∀ p, p ≠ source → p ≠ destination →
        replaceEmpty heap source destination identity p = heap p := by
  refine ⟨by simp [replaceEmpty], ?_, ?_⟩
  · simpa [replaceEmpty, Function.update_of_ne (Ne.symm ready.distinct), move] using ready.present
  · intro p notSource notDestination
    simp [replaceEmpty, Function.update_of_ne notSource,
      move_other heap source destination p notSource notDestination]

theorem duplicate_descriptor_rejected {platform : Backing.Platform}
    {frame : List Backing.Buffer} {loans : List Loan} {heap : Heap}
    {source destination : Place} {v : Vector} (different : source ≠ destination)
    (first : heap source = some v) (second : heap destination = some v) :
    ¬ Valid platform frame loans heap := by
  intro valid
  exact (valid.exclusive source destination v v different first second).1 rfl

theorem borrowed_move_rejected {heap : Heap} {loans : List Loan}
    {source destination : Place} {v : Vector} (pinned : Pinned loans source) :
    ¬ Movable heap loans source destination v := fun ready => ready.sourceFree pinned

theorem substituted_source_rejected {platform : Backing.Platform}
    {frame : List Backing.Buffer} {loans : List Loan} {heap : Heap}
    (loan : Loan) (member : loan ∈ loans) (v : Vector)
    (present : heap loan.place = some v) (different : v.values ≠ loan.values) :
    ¬ Valid platform frame loans heap := by
  intro valid
  obtain ⟨actual, located, _, _, values⟩ := valid.loans loan member
  have same := Option.some.inj (located.symm.trans present)
  exact different (same ▸ values)

theorem substituted_backing_rejected {platform : Backing.Platform}
    {frame : List Backing.Buffer} {loans : List Loan} {heap : Heap}
    (loan : Loan) (member : loan ∈ loans) (v : Vector)
    (present : heap loan.place = some v) (different : v.storage ≠ loan.storage) :
    ¬ Valid platform frame loans heap := by
  intro valid
  obtain ⟨actual, located, _, storage, _⟩ := valid.loans loan member
  have same := Option.some.inj (located.symm.trans present)
  exact different (same ▸ storage)

theorem shared_allocation_rejected {platform : Backing.Platform}
    {frame : List Backing.Buffer} {loans : List Loan} {heap : Heap}
    {source destination : Place} {v w : Vector} (different : source ≠ destination)
    (first : heap source = some v) (second : heap destination = some w)
    (address capacity : Nat) (addressPositive : 0 < address) (capacityPositive : 0 < capacity)
    (left : v.storage = .allocated address capacity addressPositive capacityPositive)
    (right : w.storage = .allocated address capacity addressPositive capacityPositive) :
    ¬ Valid platform frame loans heap := by
  intro valid
  have separate := (valid.exclusive source destination v w different first second).2
  simp only [Vector.buffer, left, right] at separate
  exact Backing.allocated_not_disjoint_self platform .events address capacity addressPositive capacityPositive separate

end Desc.Prepared.Places

/-- info: 'Desc.Prepared.Places.Place' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Places.Place

/-- info: 'Desc.Prepared.Places.Vector' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.Vector

/-- info: 'Desc.Prepared.Places.Vector.buffer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.Vector.buffer

/-- info: 'Desc.Prepared.Places.Vector.empty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.Vector.empty

/-- info: 'Desc.Prepared.Places.Heap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.Heap

/-- info: 'Desc.Prepared.Places.Loan' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.Loan

/-- info: 'Desc.Prepared.Places.Loan.Grounded' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.Loan.Grounded

/-- info: 'Desc.Prepared.Places.Pinned' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.Pinned

/-- info: 'Desc.Prepared.Places.Valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.Valid

/-- info: 'Desc.Prepared.Places.move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.move

/-- info: 'Desc.Prepared.Places.move_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.move_source

/-- info: 'Desc.Prepared.Places.move_destination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.move_destination

/-- info: 'Desc.Prepared.Places.move_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.move_other

/-- info: 'Desc.Prepared.Places.move_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.move_valid

/-- info: 'Desc.Prepared.Places.Movable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.Movable

/-- info: 'Desc.Prepared.Places.Movable.distinct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.Movable.distinct

/-- info: 'Desc.Prepared.Places.move_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.move_transfer

/-- info: 'Desc.Prepared.Places.Fresh' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.Fresh

/-- info: 'Desc.Prepared.Places.update_valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.update_valid

/-- info: 'Desc.Prepared.Places.replaceEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.replaceEmpty

/-- info: 'Desc.Prepared.Places.replaceEmpty_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.replaceEmpty_valid

/-- info: 'Desc.Prepared.Places.replaceEmpty_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.replaceEmpty_transfer

/-- info: 'Desc.Prepared.Places.duplicate_descriptor_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.duplicate_descriptor_rejected

/-- info: 'Desc.Prepared.Places.borrowed_move_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.borrowed_move_rejected

/-- info: 'Desc.Prepared.Places.substituted_source_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.substituted_source_rejected

/-- info: 'Desc.Prepared.Places.substituted_backing_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.substituted_backing_rejected

/-- info: 'Desc.Prepared.Places.shared_allocation_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Places.shared_allocation_rejected
