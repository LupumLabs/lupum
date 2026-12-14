/- Fragment masks count only slots carried by the fragment. -/
import EpochBasis.ArenaRefresh

open Aeneas Aeneas.Std Result
open minerva

namespace EpochBasis.FragmentMasks

abbrev Fragment := SlotBuffers.Fragment

/-- The mask has no visibility outside the fragment's slot range. -/
def Masked (fragment : Fragment) : Prop :=
  ∀ offset, fragment.len.val ≤ offset → fragment.visible.bv.getLsbD offset = false

/-- The source fragment representation invariant, independent of dot uniqueness. -/
structure Valid (fragment : Fragment) : Prop where
  nonempty : 0 < fragment.len.val
  width : fragment.len.val ≤ 64
  masked : Masked fragment

private theorem count_bound (mask : BitVec 64) (width : Nat)
    (masked : ∀ offset, width ≤ offset → mask.getLsbD offset = false)
    (count accumulator : Nat) :
    mask.cpopNatRec count accumulator ≤ min count width + accumulator := by
  induction count generalizing accumulator with
  | zero => simp
  | succ count ih =>
      rw [BitVec.cpopNatRec_succ]
      have bound := ih (accumulator + (mask.getLsbD count).toNat)
      by_cases within : count < width
      · have bit : (mask.getLsbD count).toNat ≤ 1 := by
          cases mask.getLsbD count <;> simp
        omega
      · rw [masked count (by omega)] at bound ⊢
        simp only [Bool.toNat_false, Nat.add_zero] at bound ⊢
        omega

/-- Extending at the old length cannot set a bit beyond the new length. -/
theorem extend_mask (mask : BitVec 64) (width : Nat)
    (masked : ∀ offset, width ≤ offset → mask.getLsbD offset = false) :
    ∀ offset, width + 1 ≤ offset →
      (mask ||| ((1#64) <<< width)).getLsbD offset = false := by
  intro offset beyond
  have cleared := masked offset (by omega)
  have different : offset - width ≠ 0 := by omega
  simp [BitVec.getLsbD_shiftLeft, cleared, different]

/-- Mask hygiene bounds the cached population count by the represented slots. -/
theorem Masked.count_le {fragment : Fragment} (masked : Masked fragment) :
    fragment.visible.bv.cpop.toNat ≤ fragment.len.val := by
  rw [BitVec.toNat_cpop]
  exact (count_bound fragment.visible.bv fragment.len.val masked 64 0).trans (by omega)

/-- Aggregate visibility needs no resource premise independent of the slot bound. -/
theorem visible_le_slots (frags : List Fragment)
    (masked : ∀ fragment ∈ frags, Masked fragment) :
    ArenaRefresh.leafVisible frags ≤ ArenaRefresh.leafSlots frags := by
  induction frags with
  | nil => simp [ArenaRefresh.leafVisible, ArenaRefresh.leafSlots]
  | cons fragment rest ih =>
      have first := Masked.count_le (masked fragment (by simp))
      have tail := ih (fun f member => masked f (by simp [member]))
      simp only [ArenaRefresh.leafVisible, ArenaRefresh.leafSlots, List.map_cons,
        List.sum_cons] at *
      omega

/-- Singleton construction initializes exactly its one represented visibility bit. -/
theorem single_spec (dot : metis.dot.Dot) (visible : Bool) :
    metis.rhapsody.thread.arena.model.Fragment.single dot visible
      ⦃ fragment => Valid fragment ∧ fragment.len.val = 1 ⦄ := by
  simp only [metis.rhapsody.thread.arena.model.Fragment.single,
    metis.dot.Dot.impl.station, metis.dot.Dot.counter_nonzero, bind_tc_ok]
  split <;> simp only [WP.spec_ok]
  all_goals
    refine ⟨⟨by change 0 < 1; omega, by change 1 ≤ 64; omega, ?_⟩, rfl⟩
    intro offset beyond
    have nonzero : offset ≠ 0 := by change 1 ≤ offset at beyond; omega
    simp [nonzero]

/-- Growing a bounded fragment preserves its representation invariant. -/
theorem Valid.extend {fragment : Fragment} (valid : Valid fragment)
    (room : fragment.len.val < 64) (length : Std.U8)
    (next : length.val = fragment.len.val + 1) (visible : Bool) :
    Valid { fragment with len := length, visible := if visible then
        ⟨fragment.visible.bv ||| ((1#64) <<< fragment.len.val)⟩ else fragment.visible } := by
  refine ⟨by dsimp; omega, by dsimp; omega, ?_⟩
  intro offset beyond
  change length.val ≤ offset at beyond
  cases visible
  · exact valid.masked offset (by omega)
  · exact extend_mask fragment.visible.bv fragment.len.val valid.masked offset (by omega)

abbrev Certified := { frags : alloc.vec.Vec Fragment // ∀ fragment ∈ frags.val, Valid fragment }

theorem Certified.widths (frags : Certified) :
    ∀ fragment ∈ frags.val.val, fragment.len.val ≤ 64 :=
  fun fragment member => (frags.property fragment member).width

theorem Certified.visible_fit (frags : Certified)
    (slotsFit : ArenaRefresh.leafSlots frags.val.val ≤ Std.Usize.max) :
    ArenaRefresh.leafVisible frags.val.val ≤ Std.Usize.max :=
  (visible_le_slots frags.val.val
    (fun fragment member => (frags.property fragment member).masked)).trans slotsFit

end EpochBasis.FragmentMasks

/-- info: 'EpochBasis.FragmentMasks.extend_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentMasks.extend_mask

/-- info: 'EpochBasis.FragmentMasks.Masked.count_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentMasks.Masked.count_le

/-- info: 'EpochBasis.FragmentMasks.visible_le_slots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentMasks.visible_le_slots

/-- info: 'EpochBasis.FragmentMasks.single_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentMasks.single_spec

/-- info: 'EpochBasis.FragmentMasks.Valid.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentMasks.Valid.extend

/-- info: 'EpochBasis.FragmentMasks.Certified.widths' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EpochBasis.FragmentMasks.Certified.widths

/-- info: 'EpochBasis.FragmentMasks.Certified.visible_fit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentMasks.Certified.visible_fit
