/- Coalescing retains every source identity and visibility bit in order. -/
import EpochBasis.FragmentMasks

open Aeneas Aeneas.Std Result
open minerva

namespace EpochBasis.FragmentSequence

abbrev Fragment := SlotBuffers.Fragment
abbrev Slot := SlotBuffers.Slot

theorem visible_bit (mask : U64) (offset : Nat) (within : offset < 64) :
    ((mask &&& (⟨(1#u64).bv.shiftLeft offset⟩ : U64)) != 0#u64) =
      mask.bv.getLsbD offset := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv_bv_eq, UScalar.bv_and, UScalar.zero_bv]
  change (mask.bv &&& BitVec.twoPow 64 offset ≠ 0#64) ↔ _
  rw [BitVec.and_twoPow]
  cases bit : mask.bv.getLsbD offset with
  | false => simp
  | true =>
      simp only [↓reduceIte, iff_true]
      intro zero
      have atOffset := congrArg (fun word : BitVec 64 => word.getLsbD offset) zero
      have set : (BitVec.twoPow 64 offset).getLsbD offset = true := by
        rw [BitVec.getLsbD_twoPow]
        simp [within]
      rw [set] at atOffset
      simp at atOffset

theorem counterAt_eq (base counter : core.num.niche_types.NonZeroU64Inner) (offset : Nat)
    (next : base.val.val + offset = counter.val.val) :
    SlotBuffers.counterAt base offset = counter := by
  apply Subtype.ext
  apply UScalar.eq_of_val_eq
  simp only [SlotBuffers.counterAt, Std.U64.ofNatCore_val_eq]
  rw [next]
  exact Nat.min_eq_right (by scalar_tac)

theorem counterAt_zero (base : core.num.niche_types.NonZeroU64Inner) :
    SlotBuffers.counterAt base 0 = base := by
  apply Subtype.ext
  apply UScalar.eq_of_val_eq
  simp only [SlotBuffers.counterAt, Std.U64.ofNatCore_val_eq, Nat.add_zero]
  scalar_tac

/-- Singleton coalescing emits exactly the supplied source slot. -/
theorem single_slots (dot : metis.dot.Dot) (visible : Bool) :
    metis.rhapsody.thread.arena.model.Fragment.single dot visible
      ⦃ fragment => SlotBuffers.fragmentSlots fragment = [(dot, visible)] ⦄ := by
  simp only [metis.rhapsody.thread.arena.model.Fragment.single,
    metis.dot.Dot.impl.station, metis.dot.Dot.counter_nonzero, bind_tc_ok]
  split <;> simp only [WP.spec_ok, SlotBuffers.fragmentSlots]
  all_goals cases dot; simp_all [SlotBuffers.slotAt, counterAt_zero]
  all_goals rfl

/-- Growth preserves the old slots and appends the exact incoming identity and bit. -/
theorem extend_slots (fragment : Fragment) (valid : FragmentMasks.Valid fragment)
    (room : fragment.len.val < 64) (length : U8)
    (next : length.val = fragment.len.val + 1) (dot : metis.dot.Dot)
    (station : fragment.station = dot.station)
    (counter : fragment.base.val.val + fragment.len.val = dot.counter.val.val)
    (visible : Bool) :
    SlotBuffers.fragmentSlots { fragment with len := length, visible := if visible then
        ⟨fragment.visible.bv ||| ((1#64) <<< fragment.len.val)⟩ else fragment.visible } =
      SlotBuffers.fragmentSlots fragment ++ [(dot, visible)] := by
  simp only [SlotBuffers.fragmentSlots, next, List.range_succ, List.map_append,
    List.map_singleton]
  apply congrArg₂ (List.append)
  · apply List.map_congr_left
    intro offset member
    have before := List.mem_range.mp member
    apply Prod.ext
    · rfl
    · simp only [SlotBuffers.slotAt]
      rw [visible_bit _ offset (by omega), visible_bit _ offset (by omega)]
      cases visible
      · rfl
      · change (fragment.visible.bv ||| BitVec.twoPow 64 fragment.len.val).getLsbD offset =
          fragment.visible.bv.getLsbD offset
        rw [BitVec.getLsbD_or, BitVec.getLsbD_twoPow]
        simp only [show fragment.len.val ≠ offset by omega, decide_false, Bool.and_false,
          Bool.or_false]
  · apply congrArg (fun slot : Slot => [slot])
    apply Prod.ext
    · change metis.dot.Dot.mk fragment.station
        (SlotBuffers.counterAt fragment.base fragment.len.val) = dot
      rw [station, counterAt_eq fragment.base dot.counter fragment.len.val counter]
    · simp only [SlotBuffers.slotAt]
      rw [visible_bit _ _ room]
      cases visible
      · exact valid.masked _ (by omega)
      · change (fragment.visible.bv ||| BitVec.twoPow 64 fragment.len.val).getLsbD
          fragment.len.val = true
        rw [BitVec.getLsbD_or, BitVec.getLsbD_twoPow]
        simp only [room, decide_true, Bool.true_and, Bool.or_true]

theorem slots_length (frags : List Fragment) :
    (frags.flatMap SlotBuffers.fragmentSlots).length = ArenaRefresh.leafSlots frags := by
  induction frags with
  | nil => rfl
  | cons first rest ih =>
      simp [SlotBuffers.fragmentSlots, ArenaRefresh.leafSlots] at ih ⊢

theorem range_visible (station : U32) (base : core.num.niche_types.NonZeroU64Inner)
    (mask : U64) (width : Nat) (within : width ≤ 64) :
    ((List.range width).map (SlotBuffers.slotAt station base mask)).countP Prod.snd =
      mask.bv.cpopNatRec width 0 := by
  induction width with
  | zero => simp
  | succ width ih =>
      rw [List.range_succ, List.map_append, List.countP_append,
        List.map_singleton, List.countP_singleton, ih (by omega),
        BitVec.cpopNatRec_succ]
      simp only [SlotBuffers.slotAt, visible_bit mask width (by omega), Nat.zero_add]
      rw [BitVec.cpopNatRec_eq (acc := (mask.bv.getLsbD width).toNat)]
      cases mask.bv.getLsbD width <;> simp

private theorem masked_tail (mask : BitVec 64) (width : Nat)
    (masked : ∀ offset, width ≤ offset → mask.getLsbD offset = false) (extra : Nat) :
    mask.cpopNatRec (width + extra) 0 = mask.cpopNatRec width 0 := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
      rw [Nat.add_succ, BitVec.cpopNatRec_succ, masked (width + extra) (by omega)]
      simpa using ih

/-- Mask hygiene makes the cached population count exact for the expanded slots. -/
theorem fragment_visible (fragment : Fragment) (valid : FragmentMasks.Valid fragment) :
    fragment.visible.bv.cpop.toNat =
      (SlotBuffers.fragmentSlots fragment).countP Prod.snd := by
  rw [SlotBuffers.fragmentSlots, range_visible _ _ _ _ valid.width, BitVec.toNat_cpop]
  have count := masked_tail fragment.visible.bv fragment.len.val valid.masked
    (64 - fragment.len.val)
  simpa only [Nat.add_sub_of_le valid.width] using count

/-- Repeated source occurrences contribute separately to cached visibility. -/
theorem slots_visible (frags : List Fragment)
    (valid : ∀ fragment ∈ frags, FragmentMasks.Valid fragment) :
    ArenaRefresh.leafVisible frags =
      (frags.flatMap SlotBuffers.fragmentSlots).countP Prod.snd := by
  rw [ArenaRefresh.leafVisible, List.countP_flatMap]
  congr 1
  apply List.map_congr_left
  intro fragment member
  exact fragment_visible fragment (valid fragment member)

end EpochBasis.FragmentSequence

/-- info: 'EpochBasis.FragmentSequence.visible_bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentSequence.visible_bit

/-- info: 'EpochBasis.FragmentSequence.counterAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentSequence.counterAt_eq

/-- info: 'EpochBasis.FragmentSequence.counterAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentSequence.counterAt_zero

/-- info: 'EpochBasis.FragmentSequence.single_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentSequence.single_slots

/-- info: 'EpochBasis.FragmentSequence.extend_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentSequence.extend_slots

/-- info: 'EpochBasis.FragmentSequence.slots_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentSequence.slots_length

/-- info: 'EpochBasis.FragmentSequence.range_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentSequence.range_visible

/-- info: 'EpochBasis.FragmentSequence.fragment_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentSequence.fragment_visible

/-- info: 'EpochBasis.FragmentSequence.slots_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentSequence.slots_visible
