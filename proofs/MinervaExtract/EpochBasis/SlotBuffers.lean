/- Exact bounded buffers used by the source slot traversal. -/
import EpochBasis.SlotFold

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis.SlotBuffers

abbrev Slot := SlotFold.Slot
abbrev Fragment := metis.rhapsody.thread.arena.model.Fragment

private theorem push_spec (values : alloc.vec.Vec T) (value : T)
    (capacity : values.val.length < Std.Usize.max) :
    alloc.vec.Vec.push values value ⦃ out => out.val = values.val ++ [value] ⦄ :=
  alloc.vec.Vec.push_spec values value capacity

private theorem index_spec (values : alloc.vec.Vec T) (index : Std.Usize)
    (within : index.val < values.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) values index
      ⦃ value => value = values.val[index.val] ⦄ :=
  alloc.vec.Vec.index_usize_spec values index within

/-- Reverse child buffering preserves the existing stack prefix within capacity. -/
theorem children_spec (stack children : alloc.vec.Vec Std.U32) (index : Std.Usize)
    (within : index.val ≤ children.val.length)
    (capacity : stack.val.length + index.val ≤ Std.Usize.max) :
    metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0_loop0 stack children index
      ⦃ out => out.val = stack.val ++ (children.val.take index.val).reverse ⦄ := by
  unfold metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0_loop0
  let target := stack.val ++ (children.val.take index.val).reverse
  apply loop.spec_decr_nat
    (measure := fun state : alloc.vec.Vec Std.U32 × Std.Usize => state.2.val)
    (inv := fun state => state.2.val ≤ children.val.length ∧
      state.1.val.length + state.2.val ≤ Std.Usize.max ∧
      state.1.val ++ (children.val.take state.2.val).reverse = target)
    (post := fun out : alloc.vec.Vec Std.U32 => out.val = target)
  · rintro ⟨current, remaining⟩ ⟨inBounds, fits, exact⟩
    dsimp only at inBounds fits exact
    unfold metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0_loop0.body
    by_cases empty : remaining = 0#usize
    · simp [empty, target] at *
      exact exact
    · have positive : 0 < remaining.val := by scalar_tac
      obtain ⟨next, subtracted, nextValue⟩ := WP.spec_imp_exists
        (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
      simp only [show (1#usize).val = 1 from rfl] at nextValue
      have boundedIndex : next.val < children.val.length := by scalar_tac
      obtain ⟨child, read, childValue⟩ := WP.spec_imp_exists (index_spec children next boundedIndex)
      obtain ⟨pushed, push, pushedValue⟩ := WP.spec_imp_exists
        (push_spec current child (by omega))
      have nonzero : (remaining != 0#usize) = true := by simp [empty]
      simp only [nonzero, ↓reduceIte, subtracted, bind_tc_ok, read, push, spec_ok]
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · simp only [pushedValue, List.length_append, List.length_singleton]
        scalar_tac
      · rw [pushedValue, childValue, List.append_assoc]
        have take := List.take_add_one (l := children.val) (i := next.val)
        have count : next.val + 1 = remaining.val := by scalar_tac
        rw [List.getElem?_eq_getElem boundedIndex] at take
        simp only [Option.toList_some] at take
        rw [count] at take
        rw [take, List.reverse_append, List.reverse_singleton] at exact
        exact exact
  · exact ⟨within, capacity, rfl⟩

def counterAt (base : core.num.niche_types.NonZeroU64Inner) (offset : Nat) :
    core.num.niche_types.NonZeroU64Inner :=
  ⟨Std.U64.ofNatCore (min Std.U64.max (base.val.val + offset)) (by scalar_tac), by
    simp only [Std.U64.ofNatCore_val_eq]
    have positive := base.property
    have maximum : 0 < Std.U64.max := by norm_num [Std.U64.max_eq]
    omega⟩

def slotAt (station : Std.U32) (base : core.num.niche_types.NonZeroU64Inner)
    (mask : Std.U64) (offset : Nat) : Slot :=
  ({ station, counter := counterAt base offset },
    (mask &&& (⟨(1#u64).bv.shiftLeft offset⟩ : Std.U64)) != 0#u64)

def fragmentSlots (fragment : Fragment) : List Slot :=
  (List.range fragment.len.val).map (slotAt fragment.station fragment.base fragment.visible)

private theorem saturating_exact (base : core.num.niche_types.NonZeroU64Inner)
    (offset : Std.U64) :
    core.num.nonzero.NonZeroU64NonZeroU64Inner.saturating_add base offset =
      ok (counterAt base offset.val) := by
  simp only [core.num.nonzero.NonZeroU64NonZeroU64Inner.saturating_add, counterAt]
  apply congrArg Result.ok
  apply Subtype.ext
  apply UScalar.eq_of_val_eq
  simp only [core.num.U64.saturating_add,
    UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat,
    Std.U64.max_eq, UScalar.max, UScalarTy.numBits]
  norm_num

/-- Fragment buffering is exact when each shift and vector push stays in bounds. -/
theorem fragment_spec (pending : alloc.vec.Vec Slot) (station : Std.U32)
    (base : core.num.niche_types.NonZeroU64Inner) (mask : Std.U64) (offset : Std.U64)
    (width : offset.val ≤ 64)
    (capacity : pending.val.length + offset.val ≤ Std.Usize.max) :
    metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0_loop1_loop0
        pending station base mask offset
      ⦃ out => out.val = pending.val ++
        ((List.range offset.val).map (slotAt station base mask)).reverse ⦄ := by
  unfold metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0_loop1_loop0
  let target := pending.val ++ ((List.range offset.val).map (slotAt station base mask)).reverse
  apply loop.spec_decr_nat
    (measure := fun state : alloc.vec.Vec Slot × Std.U64 => state.2.val)
    (inv := fun state => state.2.val ≤ 64 ∧
      state.1.val.length + state.2.val ≤ Std.Usize.max ∧
      state.1.val ++ ((List.range state.2.val).map (slotAt station base mask)).reverse = target)
    (post := fun out : alloc.vec.Vec Slot => out.val = target)
  · rintro ⟨current, remaining⟩ ⟨inWidth, fits, meaning⟩
    dsimp only at inWidth fits meaning
    unfold metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0_loop1_loop0.body
    by_cases empty : remaining = 0#u64
    · simp [empty] at *
      exact meaning
    · have positive : 0 < remaining.val := by scalar_tac
      obtain ⟨next, subtracted, nextValue⟩ := WP.spec_imp_exists
        (Std.U64.sub_spec (x := remaining) (y := 1#u64) (by scalar_tac))
      simp only [show (1#u64).val = 1 from rfl] at nextValue
      have shiftWidth : next.val < UScalarTy.U64.numBits := by norm_num [UScalarTy.numBits]; omega
      have nonzero : (remaining != 0#u64) = true := by simp [empty]
      simp only [nonzero, ↓reduceIte, subtracted, bind_tc_ok, saturating_exact,
        metis.dot.Dot.new, HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar,
        UScalar.shiftLeft, shiftWidth, lift]
      obtain ⟨pushed, push, pushedValue⟩ := WP.spec_imp_exists
        (push_spec current (slotAt station base mask next.val) (by omega))
      change (do
        let out ← alloc.vec.Vec.push current (slotAt station base mask next.val)
        ok (cont (out, next))) ⦃ _ ⦄
      rw [push]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · change next.val ≤ 64
        omega
      · change pushed.val.length + next.val ≤ Std.Usize.max
        simp only [pushedValue, List.length_append, List.length_singleton]
        omega
      · rw [pushedValue, List.append_assoc]
        have count : next.val + 1 = remaining.val := by omega
        rw [← count, List.range_succ, List.map_append, List.reverse_append] at meaning
        simpa using meaning
      · change next.val < remaining.val
        omega
  · exact ⟨width, capacity, rfl⟩

/-- A leaf buffers precisely its selected fragments, retaining each slot's visibility. -/
theorem leaf_spec (pending : alloc.vec.Vec Slot) (frags : alloc.vec.Vec Fragment)
    (index : Std.Usize) (within : index.val ≤ frags.val.length)
    (widths : ∀ frag ∈ frags.val, frag.len.val ≤ 64)
    (capacity : pending.val.length +
      ((frags.val.take index.val).flatMap fragmentSlots).length ≤ Std.Usize.max) :
    metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0_loop1 pending frags index
      ⦃ out => out.val = pending.val ++
        ((frags.val.take index.val).flatMap fragmentSlots).reverse ⦄ := by
  unfold metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0_loop1
  let target := pending.val ++ ((frags.val.take index.val).flatMap fragmentSlots).reverse
  apply loop.spec_decr_nat
    (measure := fun state : alloc.vec.Vec Slot × Std.Usize => state.2.val)
    (inv := fun state => state.2.val ≤ frags.val.length ∧
      state.1.val.length + ((frags.val.take state.2.val).flatMap fragmentSlots).length ≤
        Std.Usize.max ∧
      state.1.val ++ ((frags.val.take state.2.val).flatMap fragmentSlots).reverse = target)
    (post := fun out : alloc.vec.Vec Slot => out.val = target)
  · rintro ⟨current, remaining⟩ ⟨inBounds, fits, meaning⟩
    dsimp only at inBounds fits meaning
    unfold metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0_loop1.body
    by_cases empty : remaining = 0#usize
    · simp [empty] at *
      exact meaning
    · have positive : 0 < remaining.val := by scalar_tac
      obtain ⟨next, subtracted, nextValue⟩ := WP.spec_imp_exists
        (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
      simp only [show (1#usize).val = 1 from rfl] at nextValue
      have boundedIndex : next.val < frags.val.length := by omega
      obtain ⟨frag, read, fragValue⟩ := WP.spec_imp_exists (index_spec frags next boundedIndex)
      have take := List.take_add_one (l := frags.val) (i := next.val)
      have count : next.val + 1 = remaining.val := by omega
      rw [List.getElem?_eq_getElem boundedIndex] at take
      simp only [Option.toList_some] at take
      rw [count, ← fragValue] at take
      have member : frag ∈ frags.val := by rw [fragValue]; exact List.getElem_mem _
      let offset := core.convert.num.FromU64U8.from frag.len
      have offsetValue : offset.val = frag.len.val := by
        change (UScalar.cast .U64 frag.len).val = frag.len.val
        exact Std.U8.cast_U64_val_eq frag.len
      have fragFits : current.val.length + offset.val ≤ Std.Usize.max := by
        rw [take] at fits
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.length_append, fragmentSlots, List.length_map,
          List.length_range] at fits
        omega
      obtain ⟨pushed, push, pushedValue⟩ := WP.spec_imp_exists
        (fragment_spec current frag.station frag.base frag.visible offset
          (by rw [offsetValue]; exact widths frag member) fragFits)
      have nonzero : (remaining != 0#usize) = true := by simp [empty]
      simp only [nonzero, ↓reduceIte, subtracted, bind_tc_ok, read, lift]
      change (do
        let out ← metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0_loop1_loop0
          current frag.station frag.base frag.visible offset
        ok (cont (out, next))) ⦃ _ ⦄
      rw [push]
      have pushedSlots : pushed.val = current.val ++ (fragmentSlots frag).reverse := by
        simpa only [fragmentSlots, offsetValue] using pushedValue
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · change next.val ≤ frags.val.length
        omega
      · change pushed.val.length + ((frags.val.take next.val).flatMap fragmentSlots).length ≤ Std.Usize.max
        rw [pushedSlots]
        rw [take] at fits
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.length_append, List.length_reverse] at fits ⊢
        omega
      · rw [pushedSlots, List.append_assoc]
        rw [take, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.reverse_append] at meaning
        exact meaning
      · change next.val < remaining.val
        omega
  · exact ⟨within, capacity, rfl⟩

/-- The production leaf limits imply at most 512 buffered slots. -/
theorem leaf_slots_bound (frags : alloc.vec.Vec Fragment)
    (count : frags.val.length ≤ 8) (widths : ∀ frag ∈ frags.val, frag.len.val ≤ 64) :
    (frags.val.flatMap fragmentSlots).length ≤ 512 := by
  have bound : ∀ fragments : List Fragment,
      (∀ frag ∈ fragments, frag.len.val ≤ 64) →
      (fragments.flatMap fragmentSlots).length ≤ fragments.length * 64 := by
    intro fragments
    induction fragments with
    | nil => simp
    | cons frag rest ih =>
        intro valid
        have first := valid frag (by simp)
        have later := ih (fun held member => valid held (by simp [member]))
        simp only [List.flatMap_cons, List.length_append, fragmentSlots,
          List.length_map, List.length_range, List.length_cons]
        omega
  have bounded := bound frags.val widths
  omega

/-- A fragment wider than the mask fails at its first shift, before any push. -/
theorem fragment_excess_shift (pending : alloc.vec.Vec Slot) (station : Std.U32)
    (base : core.num.niche_types.NonZeroU64Inner) (mask offset : Std.U64)
    (wide : 64 < offset.val) :
    metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0_loop1_loop0
      pending station base mask offset = fail .integerOverflow := by
  obtain ⟨next, subtracted, nextValue⟩ := WP.spec_imp_exists
    (Std.U64.sub_spec (x := offset) (y := 1#u64) (by scalar_tac))
  have nonzero : (offset != 0#u64) = true := by
    have distinct : offset ≠ 0#u64 := by scalar_tac
    simp [distinct]
  have shiftWidth : ¬ next.val < UScalarTy.U64.numBits := by
    norm_num [UScalarTy.numBits]
    scalar_tac
  unfold metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0_loop1_loop0
  rw [loop]
  simp only [metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0_loop1_loop0.body,
    nonzero, ↓reduceIte, subtracted, bind_tc_ok, saturating_exact, metis.dot.Dot.new,
    HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, shiftWidth,
    bind_tc_fail]

end EpochBasis.SlotBuffers

/-- info: 'EpochBasis.SlotBuffers.children_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SlotBuffers.children_spec

/-- info: 'EpochBasis.SlotBuffers.fragment_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SlotBuffers.fragment_spec

/-- info: 'EpochBasis.SlotBuffers.leaf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SlotBuffers.leaf_spec

/-- info: 'EpochBasis.SlotBuffers.leaf_slots_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SlotBuffers.leaf_slots_bound

/-- info: 'EpochBasis.SlotBuffers.fragment_excess_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SlotBuffers.fragment_excess_shift
