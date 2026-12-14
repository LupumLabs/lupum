/- Exact materialization over a finite trace of the actual borrowed slot cursor. -/
import EpochBasis.ConsignmentCursor
import Station.Observations

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis.SlotFold

abbrev Dot := metis.dot.Dot
abbrev Locus := metis.rhapsody.placement.Locus
abbrev Thread := metis.rhapsody.thread.arena.OrderThread
abbrev Slots := metis.rhapsody.thread.arena.reads.Slots
abbrev Cursor := Materialization.Cursor
abbrev Map := Materialization.Map
abbrev Skeleton := alloc.collections.btree.map.BTreeMap Dot Locus Global
abbrev Parts := metis.rhapsody.refound.consignment.ConsignmentParts
abbrev State := Skeleton × Station.WholeState × Cursor
abbrev Slot := Dot × Bool

/-- A finite observation of the source cursor, including its terminating read. -/
inductive Trace : Slots → List Slot → Prop
  | done {before after : Slots}
      (read : metis.rhapsody.thread.arena.reads.Slots.next_slot before = ok (none, after)) :
      Trace before []
  | next {before after : Slots} {slot : Slot} {rest : List Slot}
      (read : metis.rhapsody.thread.arena.reads.Slots.next_slot before = ok (some slot, after))
      (tail : Trace after rest) : Trace before (slot :: rest)

def advance (map : Map) (state : State) (slot : Slot) : Result State := do
  let (emission, cursor) ← metis.rhapsody.refound.consignment.ConsignmentCursor.carry
    state.2.2 map slot.1 slot.2
  match emission with
  | none => ok (state.1, state.2.1, cursor)
  | some (dot, locus) =>
      let (_, skeleton) ← alloc.collections.btree.map.BTreeMap.insert
        core.core.clone.CloneGlobal metis.dot.Dot.Insts.CoreCmpOrd state.1 dot locus
      if slot.2 then
        let (_, visible) ← metis.dot_set.DotSet.insert state.2.1 dot
        ok (skeleton, visible, cursor)
      else ok (skeleton, state.2.1, cursor)

def materialize (map : Map) (state : State) : List Slot → Result (Skeleton × Station.WholeState)
  | [] => ok (state.1, state.2.1)
  | slot :: rest => do
      let state ← advance map state slot
      materialize map state rest

private theorem body_next (map : Map) (state : State) (before after : Slots) (slot : Slot)
    (read : metis.rhapsody.thread.arena.reads.Slots.next_slot before = ok (some slot, after)) :
    metis.rhapsody.refound.consignment.ConsignmentParts.carry_loop.body
      map state.1 state.2.1 state.2.2 before =
      (do
        let next ← advance map state slot
        ok (cont (next.1, next.2.1, next.2.2, after))) := by
  rcases slot with ⟨old, visible⟩
  simp only [metis.rhapsody.refound.consignment.ConsignmentParts.carry_loop.body,
    read, bind_tc_ok, advance, bind_assoc_eq]
  cases carried : metis.rhapsody.refound.consignment.ConsignmentCursor.carry
    state.2.2 map old visible with
  | fail error => simp_all
  | div => simp_all
  | ok pair =>
      rcases pair with ⟨emission, cursor⟩
      cases emission with
      | none => simp_all
      | some placement =>
          rcases placement with ⟨dot, locus⟩
          simp only [bind_tc_ok]
          cases inserted : alloc.collections.btree.map.BTreeMap.insert
            core.core.clone.CloneGlobal metis.dot.Dot.Insts.CoreCmpOrd state.1 dot locus with
          | fail error => simp_all
          | div => simp_all
          | ok pair =>
              rcases pair with ⟨replaced, skeleton⟩
              cases visible <;> simp_all

/-- A normally terminating source trace retains any materialization failure or divergence. -/
theorem loop_exact (map : Map) (before : Slots) (entries : List Slot)
    (trace : Trace before entries) (state : State) :
    metis.rhapsody.refound.consignment.ConsignmentParts.carry_loop
        map state.1 state.2.1 state.2.2 before = materialize map state entries := by
  induction trace generalizing state with
  | done read =>
      unfold metis.rhapsody.refound.consignment.ConsignmentParts.carry_loop
      rw [loop]
      simp [metis.rhapsody.refound.consignment.ConsignmentParts.carry_loop.body,
        read, materialize]
  | @next before after slot rest read tail ih =>
      unfold metis.rhapsody.refound.consignment.ConsignmentParts.carry_loop
      rw [loop]
      dsimp only
      rw [body_next map state before after slot read]
      cases advanced : advance map state slot with
      | fail error => simp [materialize, advanced]
      | div => simp [materialize, advanced]
      | ok next =>
          simpa [materialize, advanced,
            metis.rhapsody.refound.consignment.ConsignmentParts.carry_loop] using ih next

def initialSlots (thread : Thread) : Slots :=
  { thread,
    stack := if thread.root != metis.rhapsody.thread.NIL then
      ⟨[thread.root], by simp; scalar_tac⟩ else alloc.vec.Vec.new Std.U32,
    pending := alloc.vec.Vec.new Slot }

def initialState : State :=
  ({ entries := [] }, { stations := { entries := [] } }, { previous := none })

/-- Initialization retains the borrowed tree and schedules only its non-sentinel root. -/
theorem slots_exact (thread : Thread) :
    metis.rhapsody.thread.arena.reads.OrderThread.slots thread = ok (initialSlots thread) := by
  simp only [metis.rhapsody.thread.arena.reads.OrderThread.slots, initialSlots]
  split <;> simp [alloc.vec.Vec.push, alloc.vec.Vec.new, U32.max_eq]

/-- Exhaustion neither consults the tree nor changes the cursor. -/
theorem exhausted_exact (slots : Slots) (pending : slots.pending.val = [])
    (stack : slots.stack.val = []) :
    metis.rhapsody.thread.arena.reads.Slots.next_slot slots = ok (none, slots) := by
  unfold metis.rhapsody.thread.arena.reads.Slots.next_slot
    metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0
  rw [loop]
  simp [metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0.body,
    alloc.vec.Vec.pop, pending, stack,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  congr 2 <;> simp_all

/-- Buffered emission preserves the exact borrowed tree and traversal stack. -/
theorem buffered_exact (slots : Slots) (slot : Slot)
    (pending : slots.pending.val.getLast? = some slot) :
    metis.rhapsody.thread.arena.reads.Slots.next_slot slots =
      ok (some slot, { slots with pending :=
        ⟨slots.pending.val.dropLast, by
          have bound := slots.pending.property
          simp only [List.length_dropLast]
          omega⟩ }) := by
  unfold metis.rhapsody.thread.arena.reads.Slots.next_slot
    metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0
  rw [loop]
  simp [metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0.body,
    alloc.vec.Vec.pop, pending]

/-- The production root starts the exact finite fold with empty owned accumulators. -/
theorem root_exact (thread : Thread) (map : Map) (entries : List Slot)
    (trace : Trace (initialSlots thread) entries) :
    metis.rhapsody.refound.consignment.consignment_parts_extraction_root thread map =
      (do
        let (skeleton, visible) ← materialize map initialState entries
        ok ({ skeleton, visible } : Parts)) := by
  simp only [metis.rhapsody.refound.consignment.consignment_parts_extraction_root,
    metis.rhapsody.refound.consignment.ConsignmentParts.carry,
    alloc.collections.btree.map.BTreeMapKVGlobal.new, metis.dot_set.DotSet.new,
    metis.rhapsody.refound.consignment.ConsignmentCursor.new, bind_tc_ok, slots_exact]
  rw [show metis.rhapsody.refound.consignment.ConsignmentParts.carry_loop map
      { entries := [] } { stations := { entries := [] } } { previous := none }
      (initialSlots thread) = materialize map initialState entries from
    loop_exact map _ entries trace initialState]

/-- Each bounded image step preserves the canonical visible accumulator. -/
theorem advance_spec (map : Map) (state : State) (slot : Slot)
    (canonical : Station.WholeCanonical state.2.1)
    (bounded : (Refound.live map slot.1).val ≤ (Refound.ceiling map slot.1).val) :
    advance map state slot ⦃ next => Station.WholeCanonical next.2.1 ⦄ := by
  obtain ⟨result, carried, _⟩ := WP.spec_imp_exists
    (Materialization.carry_spec state.2.2 map slot.1 slot.2 bounded)
  unfold metis.rhapsody.refound.consignment.consignment_cursor_extraction_root at carried
  rcases result with ⟨emission, cursor⟩
  simp only [advance, carried, bind_tc_ok]
  cases emission with
  | none => exact canonical
  | some placement =>
      rcases placement with ⟨dot, locus⟩
      simp only [Refound.insert_exact, bind_tc_ok]
      cases visible : slot.2 with
      | false => simpa using canonical
      | true =>
          obtain ⟨inserted, returned, valid, _⟩ := WP.spec_imp_exists
            (Station.dot_set_insert_method_spec state.2.1 dot canonical)
          rcases inserted with ⟨added, visibleSet⟩
          simp [returned, valid]

/-- A finite schedule with per-station bounds is total in the collection model. -/
theorem materialize_spec (map : Map) (state : State) (entries : List Slot)
    (canonical : Station.WholeCanonical state.2.1)
    (bounded : ∀ slot ∈ entries,
      (Refound.live map slot.1).val ≤ (Refound.ceiling map slot.1).val) :
    materialize map state entries ⦃ result => Station.WholeCanonical result.2 ⦄ := by
  induction entries generalizing state with
  | nil => exact canonical
  | cons slot rest ih =>
      obtain ⟨next, advanced, valid⟩ := WP.spec_imp_exists
        (advance_spec map state slot canonical (bounded slot (by simp)))
      simpa [materialize, advanced] using
        ih next valid (fun entry member => bounded entry (by simp [member]))

/-- The actual root is total once finite traversal and queried map bounds are supplied. -/
theorem root_spec (thread : Thread) (map : Map) (entries : List Slot)
    (trace : Trace (initialSlots thread) entries)
    (bounded : ∀ slot ∈ entries,
      (Refound.live map slot.1).val ≤ (Refound.ceiling map slot.1).val) :
    metis.rhapsody.refound.consignment.consignment_parts_extraction_root thread map
      ⦃ parts => Station.WholeCanonical parts.visible ∧
        materialize map initialState entries = ok (parts.skeleton, parts.visible) ⦄ := by
  obtain ⟨result, returned, valid⟩ := WP.spec_imp_exists
    (materialize_spec map initialState entries
      (by simp [initialState, Station.WholeCanonical, Station.RowsOrdered]) bounded)
  rcases result with ⟨skeleton, visible⟩
  rw [root_exact thread map entries trace]
  simp [returned, valid]

/-- A sentinel-root tree yields empty parts without any map-bound premise. -/
theorem empty_root_exact (thread : Thread) (map : Map)
    (empty : thread.root = metis.rhapsody.thread.NIL) :
    metis.rhapsody.refound.consignment.consignment_parts_extraction_root thread map =
      ok ({ skeleton := { entries := [] }, visible := { stations := { entries := [] } } } :
        Parts) := by
  have trace : Trace (initialSlots thread) [] :=
    Trace.done (exhausted_exact _ rfl (by simp [initialSlots, empty, alloc.vec.Vec.new]))
  rw [root_exact thread map [] trace]
  rfl

end EpochBasis.SlotFold

/-- info: 'EpochBasis.SlotFold.loop_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SlotFold.loop_exact

/-- info: 'EpochBasis.SlotFold.slots_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SlotFold.slots_exact

/-- info: 'EpochBasis.SlotFold.exhausted_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SlotFold.exhausted_exact

/-- info: 'EpochBasis.SlotFold.buffered_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SlotFold.buffered_exact

/-- info: 'EpochBasis.SlotFold.root_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SlotFold.root_exact

/-- info: 'EpochBasis.SlotFold.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SlotFold.advance_spec

/-- info: 'EpochBasis.SlotFold.materialize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SlotFold.materialize_spec

/-- info: 'EpochBasis.SlotFold.root_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SlotFold.root_spec

/-- info: 'EpochBasis.SlotFold.empty_root_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SlotFold.empty_root_exact
