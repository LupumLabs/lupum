import Intuitif.Funs

/-!
Actual finite-source admission and consuming inspection through the pinned capture.
Private Rust fields are constructible in Lean, so validity and generated origin
histories remain explicit. Source equality is not physical owner authentication.
-/

namespace Minerva.Verification.Intuitif.RecordedRows.Runtime

open Aeneas Aeneas.Std Result ControlFlow WP intuitif_capture recorded_rows_runtime

def length (source : Source) (world : Nat) : Nat :=
  (source.lengths.val.getD world 0#usize).val

def slot (source : Source) (world index : Nat) : Option Std.Usize :=
  source.slots.val.getD (2 * world + index) none

def value (source : Source) (world : Nat) : Bool :=
  source.values.val.getD world false

def SlotValid (source : Source) (world index : Nat) : Prop :=
  ∀ target, slot source world index = some target →
    target.val < 3 ∧ (value source world = true → value source target.val = true)

def RowValid (source : Source) (world : Nat) : Prop :=
  length source world ≤ 2 ∧ ∀ index, index < length source world → SlotValid source world index

def SourceValid (source : Source) : Prop :=
  ∀ world, world < 3 → RowValid source world

def cursor (record : Record) (world : Nat) : Nat :=
  (record.cursors.val.getD world 0#usize).val

def exhausted (record : Record) (world : Nat) : Bool :=
  record.exhausted.val.getD world false

/-- Reaching the final slot does not itself establish an observed End. -/
def RecordValid (source : Source) (record : Record) : Prop :=
  ∀ world, world < 3 → cursor record world ≤ length source world ∧
    (exhausted record world = true → cursor record world = length source world)

def OwnerValid (owner : Owner) : Prop :=
  SourceValid owner.source ∧ RecordValid owner.source owner.«record»

private theorem array_index {α : Type} {n : Std.Usize} (array : Array α n)
    (index : Std.Usize) (fallback : α) (inside : index.val < n.val) :
    Array.index_usize array index = ok (array.val.getD index.val fallback) := by
  obtain ⟨entry, run, content⟩ := spec_imp_exists
    (Array.index_usize_spec array index (by simpa using inside))
  rw [run, content]
  rw [List.getD, List.getElem?_eq_getElem (by simpa using inside)]
  rfl

private theorem array_update {α : Type} {n : Std.Usize} (array : Array α n)
    (index : Std.Usize) (entry : α) (inside : index.val < n.val) :
    Array.update array index entry = ok (array.set index entry) := by
  obtain ⟨updated, run, content⟩ := spec_imp_exists
    (Array.update_spec array index entry (by simpa using inside))
  simpa only [content] using run

private theorem slice_update {α : Type} (storage : Slice α) (index : Std.Usize)
    (entry : α) (inside : index.val < storage.val.length) :
    Slice.update storage index entry = ok (storage.setAtNat index.val entry) := by
  obtain ⟨updated, run, content⟩ := spec_imp_exists (Slice.update_spec storage index entry inside)
  simp only [run, content, Slice.set]

private theorem all_extend (source : Source) (world stop : Nat)
    (prior : ∀ index, index < stop → SlotValid source world index)
    (current : SlotValid source world stop) :
    ∀ index, index < stop + 1 → SlotValid source world index := by
  intro index bound
  by_cases earlier : index < stop
  · exact prior index earlier
  · have same : index = stop := by omega
    exact same ▸ current

private theorem check_slots (source : Source) (world : Std.Usize)
    (inside : world.val < 3) (bounded : length source world.val ≤ 2) :
    ∃ result, Source.check_row_loop source.lengths source.slots source.values world 0#usize = ok result ∧
      (result = .Ok () ↔ ∀ index, index < length source world.val → SlotValid source world.val index) := by
  unfold Source.check_row_loop
  let inv := fun index : Std.Usize => index.val ≤ length source world.val ∧
    ∀ before, before < index.val → SlotValid source world.val before
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun index => length source world.val - index.val)
  · intro index state
    obtain ⟨upper, prior⟩ := state
    rw [Source.check_row_loop.body, array_index source.lengths world 0#usize inside]
    simp only [bind_tc_ok]
    by_cases active : index.val < length source world.val
    · have test : index < source.lengths.val.getD world.val 0#usize := active
      simp only [test, ite_true, SLOTS_PER_ROW]
      obtain ⟨base, multiply, baseValue⟩ := spec_imp_exists
        (Usize.mul_spec (x := world) (y := 2#usize) (by scalar_tac))
      have baseEq : base.val = 2 * world.val := by simpa [Nat.mul_comm] using baseValue
      rw [multiply]
      simp only [bind_tc_ok]
      obtain ⟨position, add, positionValue⟩ := spec_imp_exists
        (Usize.add_spec (x := base) (y := index) (by scalar_tac))
      have positionEq : position.val = 2 * world.val + index.val := by
        simpa [baseEq] using positionValue
      rw [add]
      simp only [bind_tc_ok]
      rw [array_index source.slots position none (by scalar_tac)]
      simp only [bind_tc_ok, positionEq]
      have increment : ∃ next, index + 1#usize = ok next ∧ next.val = index.val + 1 := by
        obtain ⟨next, run, content⟩ := spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        exact ⟨next, run, by simpa using content⟩
      cases entry : source.slots.val.getD (2 * world.val + index.val) none with
      | none =>
        obtain ⟨next, run, nextValue⟩ := increment
        simp only [run, bind_tc_ok, spec_ok]
        have valid : SlotValid source world.val index.val := by
          dsimp only [SlotValid, slot]
          rw [entry]
          simp
        exact ⟨⟨by omega, by simpa only [nextValue] using all_extend source world.val index.val prior valid⟩,
          by omega⟩
      | some target =>
        simp only [WORLDS]
        by_cases outside : target ≥ 3#usize
        · simp only [outside, ite_true, spec_ok]
          constructor
          · intro impossible; cases impossible
          · intro all
            have targetValid := all index.val active target (by simpa [slot] using entry)
            exact False.elim (by scalar_tac)
        · simp only [outside, ite_false, array_index source.values world false inside, bind_tc_ok]
          have targetInside : target.val < 3 := by scalar_tac
          cases origin : source.values.val.getD world.val false with
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            obtain ⟨next, run, nextValue⟩ := increment
            simp only [run, bind_tc_ok, spec_ok]
            have valid : SlotValid source world.val index.val := by
              intro other found
              have same : other = target := Option.some.inj (found.symm.trans entry)
              subst other
              exact ⟨targetInside, fun forced =>
                False.elim (Bool.false_ne_true (origin.symm.trans forced))⟩
            exact ⟨⟨by omega, by simpa only [nextValue] using all_extend source world.val index.val prior valid⟩,
              by omega⟩
          | true =>
            simp only [ite_true, array_index source.values target false targetInside, bind_tc_ok]
            cases destination : source.values.val.getD target.val false with
            | false =>
              simp only [Bool.false_eq_true, ite_false, spec_ok]
              constructor
              · intro impossible; cases impossible
              · intro all
                have targetValid := all index.val active target (by simpa [slot] using entry)
                have persistent := targetValid.2 (by simpa [value] using origin)
                exact False.elim (Bool.false_ne_true (destination.symm.trans persistent))
            | true =>
              simp only [ite_true]
              obtain ⟨next, run, nextValue⟩ := increment
              simp only [run, bind_tc_ok, spec_ok]
              have valid : SlotValid source world.val index.val := by
                intro other found
                have same : other = target := Option.some.inj (found.symm.trans entry)
                subst other
                exact ⟨targetInside, fun _ => destination⟩
              exact ⟨⟨by omega, by simpa only [nextValue] using all_extend source world.val index.val prior valid⟩,
                by omega⟩
    · have test : ¬ index < source.lengths.val.getD world.val 0#usize := active
      simp only [test, ite_false, spec_ok]
      have same : index.val = length source world.val := by omega
      exact ⟨fun _ before bound => prior before (by omega), fun _ => trivial⟩
  · exact ⟨by simp, by simp⟩

theorem check_row (source : Source) (world : Std.Usize) (inside : world.val < 3) :
    ∃ result, Source.check_row source world = ok result ∧
      (result = .Ok () ↔ RowValid source world.val) := by
  rw [Source.check_row, array_index source.lengths world 0#usize inside]
  simp only [bind_tc_ok, SLOTS_PER_ROW]
  by_cases tooLong : source.lengths.val.getD world.val 0#usize > 2#usize
  · simp only [tooLong, ite_true]
    refine ⟨_, rfl, ?_⟩
    constructor
    · intro impossible; cases impossible
    · intro admitted
      have bound := admitted.1
      exact False.elim (by dsimp [length] at bound; scalar_tac)
  · simp only [tooLong, ite_false]
    have bound : length source world.val ≤ 2 := by dsimp [length]; scalar_tac
    obtain ⟨result, run, checked⟩ := check_slots source world inside bound
    exact ⟨result, run, by simpa only [RowValid, bound, true_and] using checked⟩

theorem source_new (lengths : Array Std.Usize 3#usize) (slots : Array (Option Std.Usize) 6#usize)
    (values : Array Bool 3#usize) :
    ∃ result, rows_source lengths slots values = ok result ∧
      match result with
      | .Err _ => ¬SourceValid ⟨lengths, slots, values⟩
      | .Ok source => source = ⟨lengths, slots, values⟩ ∧ SourceValid source := by
  unfold rows_source Source.new Source.new_loop
  let source : Source := ⟨lengths, slots, values⟩
  let inv := fun world : Std.Usize => world.val ≤ 3 ∧
    ∀ before, before < world.val → RowValid source before
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun world => 3 - world.val)
  · intro world state
    obtain ⟨upper, prior⟩ := state
    rw [Source.new_loop.body]
    simp only [WORLDS]
    by_cases inside : world.val < 3
    · have test : world < 3#usize := inside
      simp only [test, ite_true]
      obtain ⟨result, run, checked⟩ := check_row source world inside
      rw [run]
      simp only [bind_tc_ok]
      cases result with
      | Err error =>
        simp only [spec_ok]
        intro valid
        have impossible := checked.mpr (valid world.val inside)
        cases impossible
      | Ok checkedValue =>
        cases checkedValue
        have row := checked.mp rfl
        obtain ⟨next, run, nextValue⟩ := spec_imp_exists
          (Usize.add_spec (x := world) (y := 1#usize) (by scalar_tac))
        have nextEq : next.val = world.val + 1 := by simpa using nextValue
        simp only [run, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro before earlier
        by_cases old : before < world.val
        · exact prior before old
        · have same : before = world.val := by omega
          exact same ▸ row
    · have test : ¬world < 3#usize := inside
      simp only [test, ite_false, spec_ok]
      exact ⟨trivial, fun before bound => prior before (by omega)⟩
  · exact ⟨by simp, by simp⟩

def initial (source : Source) : Owner :=
  ⟨source, ⟨Array.repeat 3#usize 0#usize, Array.repeat 3#usize false⟩⟩

theorem owner_new (source : Source) : rows_owner_new source = ok (initial source) := rfl

theorem initial_valid (source : Source) (valid : SourceValid source) : OwnerValid (initial source) := by
  refine ⟨valid, ?_⟩
  intro world inside
  have cases : world = 0 ∨ world = 1 ∨ world = 2 := by omega
  rcases cases with rfl | rfl | rfl <;>
    simp [initial, cursor, exhausted, Array.repeat]

def Eligible (owner : Owner) (action : Inspect) : Prop :=
  action.source.val < 3 ∧ exhausted owner.«record» action.source.val = false ∧
    action.next_slot = owner.«record».cursors.val.getD action.source.val 0#usize

def sealRecord (record : Record) (world : Std.Usize) : Record :=
  { record with exhausted := record.exhausted.set world true }

def advance (record : Record) (world next : Std.Usize) : Record :=
  { record with cursors := record.cursors.set world next }

def slotObservation : Option Std.Usize → Observation
  | none => .Disabled
  | some target => .Step target

theorem inspect_end (owner : Owner) (action : Inspect) (output : Slice Observation) (work : Std.Usize)
    (eligible : Eligible owner action) (paid : work ≠ 0#usize) (capacity : 0 < output.val.length)
    (ending : action.next_slot.val = length owner.source action.source.val) :
    rows_owner_inspect owner action output work =
      ok (.Observed { owner with «record»  := sealRecord owner.«record» action.source }
        ⟨owner.source, action, .End, owner.«record», sealRecord owner.«record» action.source⟩,
        output.setAtNat 0 .End) := by
  have inRange : ¬ action.source ≥ WORLDS := by simpa [WORLDS] using Nat.not_le_of_gt eligible.1
  have sameLength : action.next_slot = owner.source.lengths.val.getD action.source.val 0#usize :=
    UScalar.eq_of_val_eq ending
  have nonempty : ¬output.length = 0 := by simpa using Nat.ne_of_gt capacity
  simp only [rows_owner_inspect, Owner.inspect, inRange, ite_false,
    array_index owner.«record».exhausted action.source false eligible.1, bind_tc_ok]
  rw [show owner.«record».exhausted.val.getD action.source.val false = false from eligible.2.1]
  simp only [Bool.false_eq_true, ite_false,
    array_index owner.«record».cursors action.source 0#usize eligible.1, bind_tc_ok, ← eligible.2.2,
    bne_self_eq_false, Bool.false_eq_true, ite_false, paid, core.slice.Slice.is_empty,
    nonempty, decide_false, bind_tc_ok, Bool.false_eq_true, ite_false,
    array_index owner.source.lengths action.source 0#usize eligible.1, sameLength, ite_true]
  rw [array_update owner.«record».exhausted action.source true eligible.1]
  simp only [bind_tc_ok]
  rw [slice_update output 0#usize .End capacity]
  rfl

theorem inspect_slot (owner : Owner) (valid : OwnerValid owner) (action : Inspect)
    (output : Slice Observation) (work : Std.Usize) (eligible : Eligible owner action)
    (paid : work ≠ 0#usize) (capacity : 0 < output.val.length)
    (notEnding : action.next_slot.val ≠ length owner.source action.source.val) :
    ∃ next, next.val = action.next_slot.val + 1 ∧
      rows_owner_inspect owner action output work =
        ok (.Observed { owner with «record» := advance owner.«record» action.source next }
          ⟨owner.source, action, slotObservation (slot owner.source action.source.val action.next_slot.val),
            owner.«record», advance owner.«record» action.source next⟩,
          output.setAtNat 0 (slotObservation (slot owner.source action.source.val action.next_slot.val))) := by
  have row := valid.1 action.source.val eligible.1
  have worldInside : action.source.val < 3 := eligible.1
  have rowBound : length owner.source action.source.val ≤ 2 := row.1
  have recorded := valid.2 action.source.val eligible.1
  have position : action.next_slot.val = cursor owner.«record» action.source.val :=
    congrArg UScalar.val eligible.2.2
  have active : action.next_slot.val < length owner.source action.source.val := by omega
  have inRange : ¬ action.source ≥ WORLDS := by simpa [WORLDS] using Nat.not_le_of_gt eligible.1
  have different : action.next_slot ≠ owner.source.lengths.val.getD action.source.val 0#usize := by
    intro same
    exact notEnding (congrArg UScalar.val same)
  have nonempty : ¬output.length = 0 := by simpa using Nat.ne_of_gt capacity
  simp only [rows_owner_inspect, Owner.inspect, inRange, ite_false,
    array_index owner.«record».exhausted action.source false eligible.1, bind_tc_ok]
  rw [show owner.«record».exhausted.val.getD action.source.val false = false from eligible.2.1]
  simp only [Bool.false_eq_true, ite_false,
    array_index owner.«record».cursors action.source 0#usize eligible.1, bind_tc_ok, ← eligible.2.2,
    bne_self_eq_false, Bool.false_eq_true, ite_false, paid, core.slice.Slice.is_empty,
    nonempty, decide_false, bind_tc_ok, Bool.false_eq_true, ite_false,
    array_index owner.source.lengths action.source 0#usize eligible.1, different, ite_false]
  obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
    (Usize.add_spec (x := action.next_slot) (y := 1#usize) (by scalar_tac))
  have nextEq : next.val = action.next_slot.val + 1 := by simpa using nextValue
  rw [increment]
  simp only [bind_tc_ok]
  rw [array_update owner.«record».cursors action.source next eligible.1]
  simp only [bind_tc_ok, SLOTS_PER_ROW]
  obtain ⟨base, multiply, baseValue⟩ := spec_imp_exists
    (Usize.mul_spec (x := action.source) (y := 2#usize) (by scalar_tac))
  have baseEq : base.val = 2 * action.source.val := by simpa [Nat.mul_comm] using baseValue
  rw [multiply]
  simp only [bind_tc_ok]
  obtain ⟨index, add, indexValue⟩ := spec_imp_exists
    (Usize.add_spec (x := base) (y := action.next_slot) (by scalar_tac))
  have indexEq : index.val = 2 * action.source.val + action.next_slot.val := by
    simpa [baseEq] using indexValue
  rw [add]
  simp only [bind_tc_ok]
  rw [array_index owner.source.slots index none (by scalar_tac)]
  simp only [bind_tc_ok, indexEq]
  cases entry : owner.source.slots.val.getD (2 * action.source.val + action.next_slot.val) none with
  | none =>
    simp only [bind_tc_ok]
    rw [slice_update output 0#usize .Disabled capacity]
    exact ⟨next, nextEq, by simp only [slotObservation, slot, entry, advance, bind_tc_ok, UScalar.ofNatCore_val_eq]⟩
  | some target =>
    simp only [bind_tc_ok]
    rw [slice_update output 0#usize (.Step target) capacity]
    exact ⟨next, nextEq, by simp only [slotObservation, slot, entry, advance, bind_tc_ok, UScalar.ofNatCore_val_eq]⟩

theorem reject_source (owner : Owner) (action : Inspect) (output : Slice Observation) (work : Std.Usize)
    (outside : 3 ≤ action.source.val) :
    rows_owner_inspect owner action output work =
      ok (.Failed owner (.Rejected (.Source action.source)), output) := by
  have test : action.source ≥ WORLDS := by simpa [WORLDS] using outside
  simp only [rows_owner_inspect, Owner.inspect, test, ite_true]

theorem reject_ended (owner : Owner) (action : Inspect) (output : Slice Observation) (work : Std.Usize)
    (inside : action.source.val < 3) (ended : exhausted owner.«record» action.source.val = true) :
    rows_owner_inspect owner action output work =
      ok (.Failed owner (.Rejected (.Ended action.source)), output) := by
  have test : ¬action.source ≥ WORLDS := by simpa [WORLDS] using Nat.not_le_of_gt inside
  simp only [rows_owner_inspect, Owner.inspect, test, ite_false,
    array_index owner.«record».exhausted action.source false inside, bind_tc_ok]
  rw [show owner.«record».exhausted.val.getD action.source.val false = true from ended]
  rfl

theorem reject_cursor (owner : Owner) (action : Inspect) (output : Slice Observation) (work : Std.Usize)
    (inside : action.source.val < 3) (openRow : exhausted owner.«record» action.source.val = false)
    (different : action.next_slot ≠ owner.«record».cursors.val.getD action.source.val 0#usize) :
    rows_owner_inspect owner action output work =
      ok (.Failed owner (.Rejected (.Cursor action.source
        (owner.«record».cursors.val.getD action.source.val 0#usize) action.next_slot)), output) := by
  have test : ¬action.source ≥ WORLDS := by simpa [WORLDS] using Nat.not_le_of_gt inside
  simp only [rows_owner_inspect, Owner.inspect, test, ite_false,
    array_index owner.«record».exhausted action.source false inside, bind_tc_ok]
  rw [show owner.«record».exhausted.val.getD action.source.val false = false from openRow]
  simp only [Bool.false_eq_true, ite_false,
    array_index owner.«record».cursors action.source 0#usize inside, bind_tc_ok,
    bne_iff_ne.mpr different, ite_true]

theorem refuse_work (owner : Owner) (action : Inspect) (output : Slice Observation)
    (eligible : Eligible owner action) :
    rows_owner_inspect owner action output 0#usize = ok (.Failed owner (.Refused .Work), output) := by
  have test : ¬action.source ≥ WORLDS := by simpa [WORLDS] using Nat.not_le_of_gt eligible.1
  simp only [rows_owner_inspect, Owner.inspect, test, ite_false,
    array_index owner.«record».exhausted action.source false eligible.1, bind_tc_ok]
  rw [show owner.«record».exhausted.val.getD action.source.val false = false from eligible.2.1]
  simp only [Bool.false_eq_true, ite_false,
    array_index owner.«record».cursors action.source 0#usize eligible.1, bind_tc_ok, ← eligible.2.2,
    bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]

theorem refuse_storage (owner : Owner) (action : Inspect) (output : Slice Observation) (work : Std.Usize)
    (eligible : Eligible owner action) (paid : work ≠ 0#usize) (empty : output.val.length = 0) :
    rows_owner_inspect owner action output work =
      ok (.Failed owner (.Refused (.Storage 1#usize (Slice.len output))), output) := by
  have test : ¬action.source ≥ WORLDS := by simpa [WORLDS] using Nat.not_le_of_gt eligible.1
  simp only [rows_owner_inspect, Owner.inspect, test, ite_false,
    array_index owner.«record».exhausted action.source false eligible.1, bind_tc_ok]
  rw [show owner.«record».exhausted.val.getD action.source.val false = false from eligible.2.1]
  simp only [Bool.false_eq_true, ite_false,
    array_index owner.«record».cursors action.source 0#usize eligible.1, bind_tc_ok, ← eligible.2.2,
    bne_self_eq_false, Bool.false_eq_true, ite_false, paid, core.slice.Slice.is_empty,
    show output.length = 0 from empty, decide_true, bind_tc_ok, ite_true]

def Failure (owner : Owner) (action : Inspect) (output : Slice Observation) (work : Std.Usize) :
    InspectionError → Prop
  | .Rejected (.Source world) => world = action.source ∧ 3 ≤ action.source.val
  | .Rejected (.Ended world) => world = action.source ∧ action.source.val < 3 ∧
      exhausted owner.«record» action.source.val = true
  | .Rejected (.Cursor world expected supplied) => world = action.source ∧ action.source.val < 3 ∧
      exhausted owner.«record» action.source.val = false ∧
      expected = owner.«record».cursors.val.getD action.source.val 0#usize ∧
      supplied = action.next_slot ∧ supplied ≠ expected
  | .Refused .Work => Eligible owner action ∧ work = 0#usize
  | .Refused (.Storage required available) => Eligible owner action ∧ work ≠ 0#usize ∧
      required = 1#usize ∧ available = Slice.len output ∧ output.val.length = 0

/-- A relation on the actual before/after record, including the End observation. -/
def Changed (owner : Owner) (action : Inspect) (observation : Observation) (after : Record) : Prop :=
  ∀ world, world < 3 →
    if world = action.source.val then
      match observation with
      | .End => cursor after world = cursor owner.«record» world ∧ exhausted after world = true ∧
          cursor owner.«record» world = length owner.source world ∧ exhausted owner.«record» world = false
      | _ => cursor after world = cursor owner.«record» world + 1 ∧ exhausted after world = false ∧
          cursor owner.«record» world < length owner.source world ∧ exhausted owner.«record» world = false
    else cursor after world = cursor owner.«record» world ∧
      exhausted after world = exhausted owner.«record» world

private theorem array_set_value {α : Type} {n : Std.Usize} (array : Array α n)
    (index : Std.Usize) (entry fallback : α) (inside : index.val < n.val) (queried : Nat) :
    (array.set index entry).val.getD queried fallback =
      if index.val = queried then entry else array.val.getD queried fallback := by
  have bound : index.val < array.val.length := by simpa using inside
  simp only [Array.set_val_eq, List.getD, List.getElem?_set, bound, ite_true]
  split <;> simp_all

private theorem end_changed (owner : Owner) (action : Inspect) (eligible : Eligible owner action)
    (ending : action.next_slot.val = length owner.source action.source.val) :
    Changed owner action .End (sealRecord owner.«record» action.source) := by
  have recorded : cursor owner.«record» action.source.val = length owner.source action.source.val := by
    have same := congrArg UScalar.val eligible.2.2
    dsimp [cursor] at ⊢
    exact same.symm.trans ending
  intro world inside
  by_cases selected : world = action.source.val
  · subst world
    rw [if_pos rfl]
    refine ⟨rfl, ?_, recorded, eligible.2.1⟩
    simp only [exhausted, sealRecord, array_set_value owner.«record».exhausted action.source true false eligible.1,
      ite_true]
  · rw [if_neg selected]
    change cursor owner.«record» world = cursor owner.«record» world ∧ _
    refine ⟨rfl, ?_⟩
    simp only [exhausted, sealRecord, array_set_value owner.«record».exhausted action.source true false eligible.1,
      if_neg (Ne.symm selected)]

private theorem slot_changed (owner : Owner) (valid : OwnerValid owner) (action : Inspect)
    (eligible : Eligible owner action) (notEnding : action.next_slot.val ≠ length owner.source action.source.val)
    (next : Std.Usize) (increment : next.val = action.next_slot.val + 1) :
    Changed owner action (slotObservation (slot owner.source action.source.val action.next_slot.val))
      (advance owner.«record» action.source next) := by
  have position : action.next_slot.val = cursor owner.«record» action.source.val := congrArg UScalar.val eligible.2.2
  have recorded := valid.2 action.source.val eligible.1
  have active : cursor owner.«record» action.source.val < length owner.source action.source.val := by omega
  intro world inside
  by_cases selected : world = action.source.val
  · subst world
    rw [if_pos rfl]
    have changedCursor : cursor (advance owner.«record» action.source next) action.source.val =
        cursor owner.«record» action.source.val + 1 := by
      simp only [cursor, advance, array_set_value owner.«record».cursors action.source next 0#usize eligible.1, ite_true]
      exact increment.trans (by rw [position]; rfl)
    cases entry : slot owner.source action.source.val action.next_slot.val <;>
      exact ⟨changedCursor, eligible.2.1, active, eligible.2.1⟩
  · rw [if_neg selected]
    refine ⟨?_, rfl⟩
    simp only [cursor, advance, array_set_value owner.«record».cursors action.source next 0#usize eligible.1,
      if_neg (Ne.symm selected)]

def InspectionOutcome (owner : Owner) (action : Inspect) (output : Slice Observation) (work : Std.Usize) :
    Transition × Slice Observation → Prop
  | (.Failed returned error, updated) => returned = owner ∧ updated = output ∧ Failure owner action output work error
  | (.Observed returned receipt, updated) => Eligible owner action ∧ work ≠ 0#usize ∧ 0 < output.val.length ∧
      returned.source = owner.source ∧
      receipt = ⟨owner.source, action, receipt.observation, owner.«record», returned.«record»⟩ ∧
      updated = output.setAtNat 0 receipt.observation ∧
      Changed owner action receipt.observation returned.«record» ∧
      (receipt.observation = .End ∨ receipt.observation =
        slotObservation (slot owner.source action.source.val action.next_slot.val))

theorem inspect_run (owner : Owner) (valid : OwnerValid owner) (action : Inspect)
    (output : Slice Observation) (work : Std.Usize) :
    ∃ pair, rows_owner_inspect owner action output work = ok pair ∧
      InspectionOutcome owner action output work pair := by
  by_cases inside : action.source.val < 3
  · by_cases ended : exhausted owner.«record» action.source.val = true
    · exact ⟨_, reject_ended owner action output work inside ended, rfl, rfl, rfl, inside, ended⟩
    · have openRow : exhausted owner.«record» action.source.val = false := Bool.eq_false_iff.mpr ended
      by_cases same : action.next_slot = owner.«record».cursors.val.getD action.source.val 0#usize
      · have eligible : Eligible owner action := ⟨inside, openRow, same⟩
        by_cases unpaid : work = 0#usize
        · subst work
          exact ⟨_, refuse_work owner action output eligible, rfl, rfl, eligible, rfl⟩
        · by_cases empty : output.val.length = 0
          · exact ⟨_, refuse_storage owner action output work eligible unpaid empty,
              rfl, rfl, eligible, unpaid, rfl, rfl, empty⟩
          · have capacity : 0 < output.val.length := Nat.pos_of_ne_zero empty
            by_cases ending : action.next_slot.val = length owner.source action.source.val
            · refine ⟨_, inspect_end owner action output work eligible unpaid capacity ending,
                eligible, unpaid, capacity, rfl, rfl, rfl, ?_, Or.inl rfl⟩
              exact end_changed owner action eligible ending
            · obtain ⟨next, nextValue, run⟩ := inspect_slot owner valid action output work eligible unpaid capacity ending
              refine ⟨_, run, eligible, unpaid, capacity, rfl, rfl, rfl, ?_, Or.inr rfl⟩
              exact slot_changed owner valid action eligible ending next nextValue
      · exact ⟨_, reject_cursor owner action output work inside openRow same,
          rfl, rfl, rfl, inside, openRow, rfl, rfl, same⟩
  · exact ⟨_, reject_source owner action output work (by omega), rfl, rfl, rfl, by omega⟩

theorem inspect_checked (owner : Owner) (valid : OwnerValid owner) (action : Inspect)
    (output : Slice Observation) (work : Std.Usize) (pair : Transition × Slice Observation)
    (executed : rows_owner_inspect owner action output work = ok pair) :
    InspectionOutcome owner action output work pair := by
  obtain ⟨actual, run, checked⟩ := inspect_run owner valid action output work
  cases Result.ok.inj (run.symm.trans executed)
  exact checked

def rowRank (owner : Owner) (world : Nat) : Nat :=
  length owner.source world - cursor owner.«record» world +
    if exhausted owner.«record» world then 0 else 1

/-- This bounds successful inspections, including each actual End, not retries. -/
def rank (owner : Owner) : Nat := rowRank owner 0 + rowRank owner 1 + rowRank owner 2

theorem rank_bound (owner : Owner) (valid : OwnerValid owner) : rank owner ≤ 9 := by
  have row : ∀ world, world < 3 → rowRank owner world ≤ 3 := by
    intro world inside
    have bound := (valid.1 world inside).1
    unfold rowRank
    split <;> omega
  have zero := row 0 (by decide)
  have one := row 1 (by decide)
  have two := row 2 (by decide)
  unfold rank
  omega

theorem changed_valid (owner returned : Owner) (valid : OwnerValid owner) (action : Inspect)
    (observation : Observation) (source : returned.source = owner.source)
    (changed : Changed owner action observation returned.«record») : OwnerValid returned := by
  refine ⟨by rw [source]; exact valid.1, ?_⟩
  intro world inside
  rw [source]
  have prior := valid.2 world inside
  have after := changed world inside
  by_cases selected : world = action.source.val
  · rw [if_pos selected] at after
    cases observation with
    | End =>
      rw [after.1]
      exact ⟨by omega, fun _ => after.2.2.1⟩
    | Disabled | Step _ =>
      rw [after.1, after.2.1]
      exact ⟨by omega, fun impossible => False.elim (Bool.false_ne_true impossible)⟩
  · rw [if_neg selected] at after
    rw [after.1, after.2]
    exact prior

theorem changed_rank (owner returned : Owner) (action : Inspect) (observation : Observation)
    (inside : action.source.val < 3) (source : returned.source = owner.source)
    (changed : Changed owner action observation returned.«record») :
    rank returned + 1 = rank owner := by
  have row (world : Nat) (bound : world < 3) :
      if world = action.source.val then rowRank returned world + 1 = rowRank owner world
      else rowRank returned world = rowRank owner world := by
    have after := changed world bound
    by_cases selected : world = action.source.val
    · rw [if_pos selected] at after ⊢
      cases observation with
      | End =>
        simp only [rowRank, source, after.1, after.2.1, after.2.2.1, after.2.2.2,
          Bool.false_eq_true, ite_false, ite_true, Nat.sub_self, Nat.zero_add]
      | Disabled | Step _ =>
        simp only [rowRank, source, after.1, after.2.1, after.2.2.2, Bool.false_eq_true, ite_false]
        have active := after.2.2.1
        omega
    · rw [if_neg selected] at after ⊢
      simp only [rowRank, source, after.1, after.2]
  have zero := row 0 (by decide)
  have one := row 1 (by decide)
  have two := row 2 (by decide)
  have cases : action.source.val = 0 ∨ action.source.val = 1 ∨ action.source.val = 2 := by omega
  rcases cases with selected | selected | selected <;>
    simp only [selected, ite_true, ite_false, Nat.reduceEqDiff] at zero one two <;>
    unfold rank <;> omega

theorem observed_valid (owner : Owner) (valid : OwnerValid owner) (action : Inspect)
    (output updated : Slice Observation) (work : Std.Usize) (returned : Owner) (receipt : Receipt)
    (executed : rows_owner_inspect owner action output work = ok (.Observed returned receipt, updated)) :
    OwnerValid returned ∧ returned.source = owner.source ∧ rank returned + 1 = rank owner := by
  obtain ⟨eligible, _, _, source, _, _, changed, _⟩ := inspect_checked owner valid action output work _ executed
  exact ⟨changed_valid owner returned valid action receipt.observation source changed, source,
    changed_rank owner returned action receipt.observation eligible.1 source changed⟩

theorem failed_owner (owner : Owner) (valid : OwnerValid owner) (action : Inspect)
    (output updated : Slice Observation) (work : Std.Usize) (returned : Owner) (error : InspectionError)
    (executed : rows_owner_inspect owner action output work = ok (.Failed returned error, updated)) :
    returned = owner ∧ updated = output ∧ Failure owner action output work error :=
  inspect_checked owner valid action output work _ executed

theorem changed_end_origin (owner : Owner) (action : Inspect) (observation : Observation) (after : Record)
    (changed : Changed owner action observation after) (world : Nat) (inside : world < 3)
    (ended : exhausted after world = true) :
    exhausted owner.«record» world = true ∨ (world = action.source.val ∧ observation = .End) := by
  have facts := changed world inside
  by_cases selected : world = action.source.val
  · rw [if_pos selected] at facts
    cases observation with
    | End => exact Or.inr ⟨selected, rfl⟩
    | Disabled | Step _ => exact False.elim (Bool.false_ne_true (facts.2.1.symm.trans ended))
  · rw [if_neg selected] at facts
    exact Or.inl (facts.2.symm.trans ended)

theorem source_valid_of_success (lengths : Array Std.Usize 3#usize)
    (slots : Array (Option Std.Usize) 6#usize) (values : Array Bool 3#usize) (source : Source)
    (constructed : rows_source lengths slots values = ok (.Ok source)) :
    source = ⟨lengths, slots, values⟩ ∧ SourceValid source := by
  obtain ⟨result, run, checked⟩ := source_new lengths slots values
  have same := Result.ok.inj (run.symm.trans constructed)
  subst result
  exact checked

/-- Histories contain only equations to the actual generated roots. The list is newest first. -/
inductive History : Owner → Nat → List Receipt → Prop
  | start (lengths : Array Std.Usize 3#usize) (slots : Array (Option Std.Usize) 6#usize)
      (values : Array Bool 3#usize) (source : Source) (owner : Owner)
      (admitted : rows_source lengths slots values = ok (.Ok source))
      (constructed : rows_owner_new source = ok owner) : History owner 0 []
  | observed {owner count receipts action output work returned receipt updated}
      (before : History owner count receipts)
      (executed : rows_owner_inspect owner action output work = ok (.Observed returned receipt, updated)) :
      History returned (count + 1) (receipt :: receipts)
  | failed {owner count receipts action output work returned error updated}
      (before : History owner count receipts)
      (executed : rows_owner_inspect owner action output work = ok (.Failed returned error, updated)) :
      History returned count receipts

theorem history_valid (owner : Owner) (count : Nat) (receipts : List Receipt)
    (history : History owner count receipts) : OwnerValid owner := by
  induction history with
  | start lengths slots values source owner admitted constructed =>
    have same : owner = initial source := Result.ok.inj (constructed.symm.trans (owner_new source))
    rw [same]
    exact initial_valid source (source_valid_of_success lengths slots values source admitted).2
  | observed before executed ih => exact (observed_valid _ ih _ _ _ _ _ _ executed).1
  | failed before executed ih =>
    rw [(failed_owner _ ih _ _ _ _ _ _ executed).1]
    exact ih

theorem history_bound (owner : Owner) (count : Nat) (receipts : List Receipt)
    (history : History owner count receipts) : rank owner + count ≤ 9 := by
  induction history with
  | start lengths slots values source owner admitted constructed =>
    simpa using rank_bound owner (history_valid owner 0 [] (.start lengths slots values source owner admitted constructed))
  | observed before executed ih =>
    have progressed := (observed_valid _ (history_valid _ _ _ before) _ _ _ _ _ _ executed).2.2
    omega
  | failed before executed ih =>
    rw [(failed_owner _ (history_valid _ _ _ before) _ _ _ _ _ _ executed).1]
    exact ih

theorem productive_bound (owner : Owner) (count : Nat) (receipts : List Receipt)
    (history : History owner count receipts) : count ≤ 9 := by
  have bound := history_bound owner count receipts history
  omega

theorem history_end_origin (owner : Owner) (count : Nat) (receipts : List Receipt)
    (history : History owner count receipts) (world : Nat) (inside : world < 3)
    (ended : exhausted owner.«record» world = true) :
    ∃ receipt ∈ receipts, receipt.source = owner.source ∧ receipt.action.source.val = world ∧
      receipt.observation = .End := by
  induction history with
  | start lengths slots values source owner admitted constructed =>
    have same : owner = initial source := Result.ok.inj (constructed.symm.trans (owner_new source))
    rw [same] at ended
    have cases : world = 0 ∨ world = 1 ∨ world = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> simp [initial, exhausted, Array.repeat] at ended
  | @observed before count receipts action output work returned receipt updated history executed ih =>
    obtain ⟨_, _, _, source, receiptEq, _, changed, _⟩ :=
      inspect_checked before (history_valid _ _ _ history) action output work _ executed
    rcases changed_end_origin before action receipt.observation returned.«record» changed world inside ended with
      prior | ⟨selected, observedEnd⟩
    · obtain ⟨old, member, sameSource, sameWorld, observation⟩ := ih prior
      exact ⟨old, List.mem_cons_of_mem receipt member, sameSource.trans source.symm, sameWorld, observation⟩
    · have receiptSource : receipt.source = before.source := congrArg Receipt.source receiptEq
      have receiptAction : receipt.action = action := congrArg Receipt.action receiptEq
      exact ⟨receipt, List.mem_cons_self, receiptSource.trans source.symm,
        by rw [receiptAction]; exact selected.symm, observedEnd⟩
  | @failed before count receipts action output work returned error updated history executed ih =>
    have same := (failed_owner before (history_valid _ _ _ history) action output updated work returned error executed).1
    subst returned
    exact ih ended

def ReceiptValid (receipt : Receipt) : Prop :=
  let before : Owner := ⟨receipt.source, receipt.before⟩
  OwnerValid before ∧ RecordValid receipt.source receipt.after ∧
    Eligible before receipt.action ∧ Changed before receipt.action receipt.observation receipt.after ∧
    (receipt.observation = .End →
      receipt.action.next_slot.val = length receipt.source receipt.action.source.val) ∧
    (receipt.observation ≠ .End → receipt.observation = slotObservation
      (slot receipt.source receipt.action.source.val receipt.action.next_slot.val))

theorem observed_receipt (owner : Owner) (valid : OwnerValid owner) (action : Inspect)
    (output updated : Slice Observation) (work : Std.Usize) (returned : Owner) (receipt : Receipt)
    (executed : rows_owner_inspect owner action output work = ok (.Observed returned receipt, updated)) :
    ReceiptValid receipt := by
  obtain ⟨eligible, _, _, source, receiptEq, _, changed, observed⟩ :=
    inspect_checked owner valid action output work _ executed
  have shape : (⟨receipt.source, receipt.before⟩ : Owner) = owner := by
    rw [receiptEq]
  have after : receipt.after = returned.«record» := by rw [receiptEq]
  dsimp only [ReceiptValid]
  rw [shape, after]
  refine ⟨valid, ?_, ?_, ?_, ?_⟩
  · have checked := (observed_valid owner valid action output updated work returned receipt executed).1.2
    simpa only [source, show receipt.source = owner.source by rw [receiptEq]] using checked
  · simpa only [show receipt.action = action by rw [receiptEq]] using eligible
  · simpa only [show receipt.action = action by rw [receiptEq]] using changed
  · constructor
    · intro ended
      have selected := changed action.source.val eligible.1
      rw [if_pos rfl, ended] at selected
      have position := congrArg UScalar.val eligible.2.2
      simpa only [show receipt.source = owner.source by rw [receiptEq],
        show receipt.action = action by rw [receiptEq]] using position.trans selected.2.2.1
    · intro notEnd
      rcases observed with ended | entry
      · exact False.elim (notEnd ended)
      · simpa only [show receipt.source = owner.source by rw [receiptEq],
          show receipt.action = action by rw [receiptEq]] using entry

theorem observed_buffer (owner : Owner) (valid : OwnerValid owner) (action : Inspect)
    (output updated : Slice Observation) (work : Std.Usize) (returned : Owner) (receipt : Receipt)
    (executed : rows_owner_inspect owner action output work = ok (.Observed returned receipt, updated)) :
    updated.val.length = output.val.length ∧ updated.val.getD 0 .End = receipt.observation ∧
      ∀ index, index ≠ 0 → ∀ fallback,
        updated.val.getD index fallback = output.val.getD index fallback := by
  obtain ⟨_, _, capacity, _, _, written, _, _⟩ := inspect_checked owner valid action output work _ executed
  rw [written]
  refine ⟨by simp [Slice.setAtNat], ?_, ?_⟩
  · cases contents : output.val with
    | nil => simp only [contents, List.length_nil, Nat.lt_irrefl] at capacity
    | cons head tail => simp [Slice.setAtNat, contents]
  · intro index different fallback
    simp [Slice.setAtNat, List.getD, different.symm]

theorem history_receipts_valid (owner : Owner) (count : Nat) (receipts : List Receipt)
    (history : History owner count receipts) :
    ∀ receipt ∈ receipts, ReceiptValid receipt ∧ receipt.source = owner.source := by
  induction history with
  | start => simp
  | @observed before count receipts action output work returned receipt updated history executed ih =>
    intro retained member
    have source := (observed_valid before (history_valid _ _ _ history) action output updated work
      returned receipt executed).2.1
    rcases List.mem_cons.mp member with same | prior
    · subst retained
      have receiptEq := (inspect_checked before (history_valid _ _ _ history) action output work _ executed).2.2.2.2.1
      exact ⟨observed_receipt before (history_valid _ _ _ history) action output updated work returned receipt executed,
        (congrArg Receipt.source receiptEq).trans source.symm⟩
    · obtain ⟨valid, origin⟩ := ih retained prior
      exact ⟨valid, origin.trans source.symm⟩
  | @failed before count receipts action output work returned error updated history executed ih =>
    have same := (failed_owner before (history_valid _ _ _ history) action output updated work returned error executed).1
    subst returned
    exact ih

theorem history_end_coordinate (owner : Owner) (count : Nat) (receipts : List Receipt)
    (history : History owner count receipts) (world : Nat) (inside : world < 3)
    (ended : exhausted owner.«record» world = true) :
    ∃ receipt ∈ receipts, receipt.source = owner.source ∧ receipt.action.source.val = world ∧
      receipt.action.next_slot.val = length owner.source world ∧ receipt.observation = .End := by
  obtain ⟨receipt, member, source, selected, observedEnd⟩ :=
    history_end_origin owner count receipts history world inside ended
  have checked := (history_receipts_valid owner count receipts history receipt member).1
  have ending := checked.2.2.2.2.1 observedEnd
  rw [source, selected] at ending
  exact ⟨receipt, member, source, selected, ending, observedEnd⟩

theorem history_source_origin (owner : Owner) (count : Nat) (receipts : List Receipt)
    (history : History owner count receipts) :
    rows_source owner.source.lengths owner.source.slots owner.source.values = ok (.Ok owner.source) := by
  obtain ⟨result, run, checked⟩ := source_new owner.source.lengths owner.source.slots owner.source.values
  cases result with
  | Err error => exact False.elim (checked (history_valid owner count receipts history).1)
  | Ok source =>
    rw [checked.1] at run
    exact run

end Minerva.Verification.Intuitif.RecordedRows.Runtime

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.length

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.slot

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.value

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.SlotValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.SlotValid

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.RowValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.RowValid

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.SourceValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.SourceValid

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.cursor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.cursor

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.exhausted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.exhausted

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.RecordValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.RecordValid

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.OwnerValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.OwnerValid

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.check_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.check_row

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.source_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.source_new

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.initial

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.owner_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.owner_new

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.initial_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.initial_valid

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.Eligible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.Eligible

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.sealRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.sealRecord

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.advance

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.slotObservation' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.slotObservation

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.inspect_end' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.inspect_end

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.inspect_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.inspect_slot

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.reject_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.reject_source

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.reject_ended' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.reject_ended

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.reject_cursor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.reject_cursor

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.refuse_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.refuse_work

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.refuse_storage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.refuse_storage

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.Failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.Failure

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.Changed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.Changed

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.InspectionOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.InspectionOutcome

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.inspect_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.inspect_run

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.inspect_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.inspect_checked

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.rowRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.rowRank

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.rank

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.rank_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.rank_bound

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.changed_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.changed_valid

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.changed_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.changed_rank

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.observed_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.observed_valid

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.failed_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.failed_owner

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.changed_end_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.changed_end_origin

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.source_valid_of_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.source_valid_of_success

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.History' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.History

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.history_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.history_valid

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.history_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.history_bound

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.productive_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.productive_bound

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.history_end_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.history_end_origin

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.ReceiptValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.ReceiptValid

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.observed_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.observed_receipt

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.observed_buffer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.observed_buffer

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.history_receipts_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.history_receipts_valid

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.history_end_coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.history_end_coordinate

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Runtime.history_source_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Runtime.history_source_origin
