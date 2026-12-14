import Minerva.Verification.DependentPayload.PublicWriterGrantedEntry
import Minerva.Verification.DependentPayload.PublicWriterStorage

/-! Representation preservation for actual public-writer storage operations.
The family retains whole original returns. Removal evidence describes the actual
returned data historically; it is neither current custody nor a new grant. -/

namespace Minerva.Verification.DependentPayload.PublicWriterRepresentation

open Aeneas Aeneas.Std Result
open dependent_writer.public_writer
open _root_.public_controller (Control)
open PublicWriterExecution PublicWriterStorage PublicWriterGrantedEntry

theorem empty_preserved (counter : Option U32) :
    Rep (fun _ => none) (idle ⟨.Empty, counter, .Vacant, .Vacant⟩) := by
  constructor
  · intro selected
    cases selected <;> simp [idle, PublicController.fifo]
  · intro selected
    cases selected <;> rfl
  · intro selected original retained
    cases retained
  · intro first second firstAt
    cases firstAt
  · intro selected key
    cases selected <;> intro impossible <;> cases impossible

theorem new_preserved :
    ∃ back, Store.new = ok (⟨.Empty, some 0#u32, .Vacant, .Vacant⟩, back) ∧
      Rep (fun _ => none) (idle ⟨.Empty, some 0#u32, .Vacant, .Vacant⟩) :=
  ⟨_, new_exact, empty_preserved _⟩

theorem nextSlot_not_enrolled (control : Control) (room : Room control) :
    nextSlot control ∉ PublicController.fifo control := by
  cases control <;> simp_all [Room, nextSlot, PublicController.fifo]

theorem free_slot {originals : Originals} {store : Store}
    (represented : Rep originals (idle store)) (room : Room store.control) :
    originals (nextSlot store.control) = none ∧
      getCell store (nextSlot store.control) = .Vacant := by
  have absent : originals (nextSlot store.control) = none := by
    by_contra occupied
    exact nextSlot_not_enrolled store.control room
      ((represented.occupied _).mpr occupied)
  refine ⟨absent, ?_⟩
  simpa only [idle, absent] using represented.cells (nextSlot store.control)

theorem afterInstall_members (control : Control) (room : Room control) (slot : Bool) :
    slot ∈ PublicController.fifo (afterInstall control) ↔
      slot = nextSlot control ∨ slot ∈ PublicController.fifo control := by
  rw [installed_fifo control room]
  simp [or_comm]

theorem issued_occurrence_ne (old : Key) (fresh : U32)
    (prior : IssuedBefore old (some fresh)) : old.occurrence ≠ fresh := by
  intro same
  have strict : old.occurrence.val < fresh.val := prior
  exact (Nat.ne_of_lt strict) (congrArg (fun value : U32 => value.val) same)

/-- The supplied original is inserted itself, with its complete heterogeneous
return and callbacks. The checked issuer determines its occurrence; the source
call uses that original's explicitly associated epoch. -/
theorem install_preserved {originals : Originals} {store : Store}
    (represented : Rep originals (idle store)) (original : Original)
    (room : Room store.control)
    (counter : store.next_occurrence = some original.key.occurrence) :
    Rep (updateOriginals originals (nextSlot store.control) (some original))
      (idle (installed store original.key.epoch original.key.occurrence
        original.returned.receipt.owner).store) := by
  constructor
  · intro slot
    change slot ∈ PublicController.fifo (afterInstall store.control) ↔ _
    rw [afterInstall_members store.control room slot]
    by_cases same : slot = nextSlot store.control
    · simp [updateOriginals, same]
    · simpa only [idle, updateOriginals, if_neg same, same, false_or, if_false]
        using represented.occupied slot
  · intro slot
    by_cases same : slot = nextSlot store.control
    · subst slot
      rw [updateOriginals_selected]
      change CellRep original (getCell
        (installed store original.key.epoch original.key.occurrence
          original.returned.receipt.owner).store (nextSlot store.control))
      rw [installed_selected]
      exact .ready _ _
    · have other : slot = !(nextSlot store.control) := by
        cases slot <;> cases choice : nextSlot store.control <;> simp_all
      rw [other, updateOriginals_other]
      simpa only [idle, installed_other] using represented.cells (!(nextSlot store.control))
  · intro slot retained retainedAt
    change IssuedBefore retained.key (U32.checked_add original.key.occurrence 1#u32)
    by_cases same : slot = nextSlot store.control
    · have equal : original = retained := by simpa [updateOriginals, same] using retainedAt
      subst retained
      exact issued_after original.key
    · have oldAt : originals slot = some retained := by
        simpa only [updateOriginals, if_neg same] using retainedAt
      apply previously_issued_after retained.key original.key.occurrence
      simpa only [idle, counter] using represented.issued slot retained oldAt
  · intro first second firstAt secondAt
    cases selected : nextSlot store.control
    · have firstEq : original = first := by simpa [updateOriginals, selected] using firstAt
      have oldAt : originals true = some second := by
        simpa [updateOriginals, selected] using secondAt
      subst first
      have prior : IssuedBefore second.key (some original.key.occurrence) := by
        simpa only [idle, counter] using represented.issued true second oldAt
      exact Ne.symm (issued_occurrence_ne second.key original.key.occurrence prior)
    · have secondEq : original = second := by simpa [updateOriginals, selected] using secondAt
      have oldAt : originals false = some first := by
        simpa [updateOriginals, selected] using firstAt
      subst second
      have prior : IssuedBefore first.key (some original.key.occurrence) := by
        simpa only [idle, counter] using represented.issued false first oldAt
      exact issued_occurrence_ne first.key original.key.occurrence prior
  · intro slot key
    by_cases same : slot = nextSlot store.control
    · subst slot
      change getCell (installed store original.key.epoch original.key.occurrence
        original.returned.receipt.owner).store (nextSlot store.control) ≠ .Held key
      rw [installed_selected]
      intro impossible
      cases impossible
    · have other : slot = !(nextSlot store.control) := by
        cases slot <;> cases choice : nextSlot store.control <;> simp_all
      change getCell (installed store original.key.epoch original.key.occurrence
        original.returned.receipt.owner).store slot ≠ .Held key
      rw [other, installed_other]
      exact represented.heldLocal _ key

/-- Actual generated installation and successor representation travel together;
vacancy is derived from the old representation and public capacity domain. -/
theorem install_source {originals : Originals} {store : Store}
    (represented : Rep originals (idle store)) (original : Original)
    (room : Room store.control)
    (counter : store.next_occurrence = some original.key.occurrence) :
    ∃ back, Store.install store original.key.epoch original.returned.receipt.owner =
        ok (installed store original.key.epoch original.key.occurrence
          original.returned.receipt.owner, back) ∧
      back (installed store original.key.epoch original.key.occurrence
        original.returned.receipt.owner) = (store, original.returned.receipt.owner) ∧
      Rep (updateOriginals originals (nextSlot store.control) (some original))
        (idle (installed store original.key.epoch original.key.occurrence
          original.returned.receipt.owner).store) := by
  obtain ⟨back, source, restored⟩ := install_ready store original.key.epoch original.key.occurrence
    original.returned.receipt.owner room counter (free_slot represented room).2
  exact ⟨back, source, restored, install_preserved represented original room counter⟩

/-- Preparation failure leaves the represented family unchanged and returns the
complete supplied owner; it is not a completed protocol Return response. -/
theorem install_refused_preserved {originals : Originals} {store : Store}
    (represented : Rep originals (idle store)) (epoch : U32) (owner : dependent_writer.Produced)
    (error : PreparationError) (refused : preparation store = ok (.Err error)) :
    ∃ back, Store.install store epoch owner =
        ok (⟨store, .NotAdmitted error, some owner⟩, back) ∧
      back ⟨store, .NotAdmitted error, some owner⟩ = (store, owner) ∧
      Rep originals (idle store) := by
  obtain ⟨back, source, restored⟩ := install_not_admitted store epoch owner error refused
  exact ⟨back, source, restored, represented⟩

theorem exhausted_preserved {originals : Originals} {store : Store}
    (represented : Rep originals (idle store)) (epoch : U32) (owner : dependent_writer.Produced)
    (room : Room store.control) (exhausted : store.next_occurrence = none) :
    ∃ back, Store.install store epoch owner =
        ok (⟨store, .NotAdmitted .Exhausted, some owner⟩, back) ∧
      back ⟨store, .NotAdmitted .Exhausted, some owner⟩ = (store, owner) ∧
      Rep originals (idle store) :=
  install_refused_preserved represented epoch owner .Exhausted
    (preparation_exhausted store room exhausted)

theorem cell_revoked {original : Original} {cell : Cell} (represented : CellRep original cell) :
    CellRep original (revoked cell) := by
  cases represented with
  | ready slot queued => exact .ready _ _
  | held => exact .held
  | spent => exact .spent
  | written owner packet => exact .written owner packet
  | uncertain owner packet => exact .uncertain owner packet

theorem revoked_not_held (cell : Cell) (unheld : ∀ key, cell ≠ .Held key) :
    ∀ key, revoked cell ≠ .Held key := by
  intro key
  cases cell with
  | Held actual => exact False.elim (unheld actual rfl)
  | _ => intro impossible; cases impossible

theorem maintained_cell (store : Store) (first second selected : Bool) :
    getCell (maintained store first second).store selected =
      if (if selected then second else first) then revoked (getCell store selected)
      else getCell store selected := by
  cases selected <;> cases first <;> cases second <;> rfl

theorem maintain_preserved {originals : Originals} {store : Store}
    (represented : Rep originals (idle store)) (first second : Bool) :
    Rep originals (idle (maintained store first second).store) := by
  constructor
  · exact represented.occupied
  · intro selected
    simp only [idle, maintained_cell]
    cases retained : originals selected with
    | none =>
        change (if (if selected then second else first) then revoked (getCell store selected)
          else getCell store selected) = .Vacant
        have previous : getCell store selected = .Vacant := by
          simpa only [idle, retained] using represented.cells selected
        rw [previous]
        cases (if selected then second else first) <;> rfl
    | some original =>
        change CellRep original
          (if (if selected then second else first) then revoked (getCell store selected)
            else getCell store selected)
        have previous : CellRep original (getCell store selected) := by
          simpa only [idle, retained] using represented.cells selected
        by_cases gate : (if selected then second else first) = true
        · rw [if_pos gate]
          exact cell_revoked previous
        · rw [if_neg gate]
          exact previous
  · exact represented.issued
  · exact represented.distinct
  · intro selected key
    change getCell (maintained store first second).store selected ≠ .Held key
    rw [maintained_cell]
    by_cases gate : (if selected then second else first) = true
    · rw [if_pos gate]
      exact revoked_not_held _ (represented.heldLocal selected) key
    · rw [if_neg gate]
      exact represented.heldLocal selected key

theorem maintain_source {originals : Originals} {store : Store}
    (represented : Rep originals (idle store)) (first second : Bool) :
    ∃ back, Store.maintain store first second = ok (maintained store first second, back) ∧
      back (maintained store first second) = store ∧
      Rep originals (idle (maintained store first second).store) := by
  obtain ⟨back, source, restored⟩ := maintain_exact store first second
  exact ⟨back, source, restored, maintain_preserved represented first second⟩

theorem oldest_enrolled (control : Control) (selected : Bool)
    (selectedOldest : oldest control = some selected) :
    selected ∈ PublicController.fifo control := by
  cases control <;> cases selected <;> simp_all [oldest, PublicController.fifo]

theorem afterRetire_members (control : Control) (selected slot : Bool)
    (selectedOldest : oldest control = some selected) :
    slot ∈ PublicController.fifo (afterRetire control) ↔
      slot ≠ selected ∧ slot ∈ PublicController.fifo control := by
  cases control <;> cases selected <;> cases slot <;>
    simp_all [oldest, PublicController.fifo, afterRetire]

/-- All represented occupied phases other than the private held cut return an
actual complete removed value, associated with this same original return. -/
theorem cell_removed {original : Original} {cell : Cell}
    (represented : CellRep original cell) (unheld : ∀ key, cell ≠ .Held key) :
    ∃ removed, removal cell = .Ok removed ∧ RemovedRep original removed := by
  cases represented with
  | ready slot queued => exact ⟨_, rfl, .pending _ _⟩
  | held => exact False.elim (unheld original.key rfl)
  | spent => exact ⟨_, rfl, .packet⟩
  | written owner packet => exact ⟨_, rfl, .written owner packet⟩
  | uncertain owner packet => exact ⟨_, rfl, .uncertain owner packet⟩

theorem retire_empty_preserved {originals : Originals} {store : Store}
    (represented : Rep originals (idle store)) (empty : oldest store.control = none) :
    retired store = ⟨store, .Empty, none⟩ ∧ Rep originals (idle (retired store).store) := by
  have unchanged : retired store = ⟨store, .Empty, none⟩ := by
    simp only [retired, empty]
  rw [unchanged]
  exact ⟨rfl, represented⟩

theorem retire_preserved {originals : Originals} {store : Store}
    (represented : Rep originals (idle store)) (selected : Bool)
    (selectedOldest : oldest store.control = some selected) :
    ∃ original removed, originals selected = some original ∧
      (retired store).removed = some removed ∧ RemovedRep original removed ∧
      Rep (updateOriginals originals selected none) (idle (retired store).store) := by
  have occupied : originals selected ≠ none :=
    (represented.occupied selected).mp (oldest_enrolled store.control selected selectedOldest)
  cases retained : originals selected with
  | none => exact False.elim (occupied retained)
  | some original =>
      have current : CellRep original (getCell store selected) := by
        simpa only [idle, retained] using represented.cells selected
      obtain ⟨removed, removalEq, associated⟩ := cell_removed current (represented.heldLocal selected)
      have facts := retired_success store selected removed selectedOldest removalEq
      refine ⟨original, removed, rfl, facts.1, associated, ?_⟩
      constructor
      · intro slot
        change slot ∈ PublicController.fifo (retired store).store.control ↔ _
        rw [facts.2.2.1, afterRetire_members store.control selected slot selectedOldest]
        by_cases same : slot = selected
        · simp [updateOriginals, same]
        · simp only [updateOriginals, if_neg same]
          constructor
          · intro included
            exact (represented.occupied slot).mp included.2
          · intro retainedAt
            exact ⟨same, (represented.occupied slot).mpr retainedAt⟩
      · intro slot
        by_cases same : slot = selected
        · subst slot
          rw [updateOriginals_selected]
          exact facts.2.2.2.1
        · have other : slot = !selected := by cases slot <;> cases selected <;> simp_all
          rw [other, updateOriginals_other]
          simpa only [idle, retired_other store selected selectedOldest]
            using represented.cells (!selected)
      · intro slot original retainedAt
        change IssuedBefore original.key (retired store).store.next_occurrence
        rw [retired_issuer]
        by_cases same : slot = selected
        · simp [updateOriginals, same] at retainedAt
        · exact represented.issued slot original
            (by simpa only [updateOriginals, if_neg same] using retainedAt)
      · intro first second firstAt secondAt
        cases selected <;> simp [updateOriginals] at firstAt secondAt
      · intro slot key
        change getCell (retired store).store slot ≠ .Held key
        by_cases same : slot = selected
        · rw [same, facts.2.2.2.1]
          intro impossible
          cases impossible
        · have other : slot = !selected := by cases slot <;> cases selected <;> simp_all
          rw [other, retired_other store selected selectedOldest]
          exact represented.heldLocal _ key

/-- The generated source returns this same removed value and callback. Its
association is historical, while only the remaining family represents custody. -/
theorem retire_source {originals : Originals} {store : Store}
    (represented : Rep originals (idle store)) (selected : Bool)
    (selectedOldest : oldest store.control = some selected) :
    ∃ back original removed,
      Store.retire_oldest store = ok (retired store, back) ∧
      back (retired store) = store ∧ originals selected = some original ∧
      (retired store).removed = some removed ∧ RemovedRep original removed ∧
      Rep (updateOriginals originals selected none) (idle (retired store).store) := by
  obtain ⟨back, source, restored⟩ := retire_exact store
  obtain ⟨original, removed, retained, returned, associated, after⟩ :=
    retire_preserved represented selected selectedOldest
  exact ⟨back, original, removed, source, restored, retained, returned, associated, after⟩

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.empty_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.empty_preserved

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.new_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.new_preserved

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.nextSlot_not_enrolled' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.nextSlot_not_enrolled

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.free_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.free_slot

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.afterInstall_members' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.afterInstall_members

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.issued_occurrence_ne' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.issued_occurrence_ne

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.install_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.install_preserved

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.install_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.install_source

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.install_refused_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.install_refused_preserved

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.exhausted_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.exhausted_preserved

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.cell_revoked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.cell_revoked

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.revoked_not_held' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.revoked_not_held

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.maintained_cell' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.maintained_cell

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.maintain_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.maintain_preserved

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.maintain_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.maintain_source

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.oldest_enrolled' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.oldest_enrolled

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.afterRetire_members' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.afterRetire_members

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.cell_removed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.cell_removed

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.retire_empty_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.retire_empty_preserved

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.retire_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.retire_preserved

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterRepresentation.retire_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterRepresentation.retire_source

end Minerva.Verification.DependentPayload.PublicWriterRepresentation
