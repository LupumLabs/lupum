import Anna.Routes

/-! Growth is proportional to received bytes, never to an untrusted length. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.buffer Anna.Routes

namespace Anna.Growth

theorem ceiling_exact (requested : Std.Usize) :
    ∃ limit, ceiling requested = ok limit ∧
      limit.val = min requested.val (2 ^ (System.Platform.numBits - 1) - 1) := by
  simp only [ceiling, lift, bind_tc_ok, ← show sliceMax = IScalar.hcast .Usize core.num.Isize.MAX from rfl,
    gt_iff_lt, UScalar.lt_equiv, ← slice_max]
  split
  · exact ⟨_, rfl, by omega⟩
  · exact ⟨_, rfl, by omega⟩

/-- info: 'Anna.Growth.ceiling_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ceiling_exact

private theorem double_fits : sliceMax.val * 2 ≤ UScalar.max .Usize := by
  rw [slice_max, UScalar.max, UScalarTy.Usize_numBits_eq]
  cases System.Platform.numBits_eq <;> simp [*]

/-- The current allocation may be larger than this frame. A new request
    fits the limit and covers all incoming bytes without reserving the
    rest of a large frame up front. -/
theorem additional_exact (held incoming capacity limit : Std.Usize)
    (allocated : held.val ≤ capacity.val) (fits : held.val + incoming.val ≤ limit.val)
    (bounded : limit.val ≤ sliceMax.val) :
    ∃ extra, additional held incoming capacity limit = ok extra ∧
      (extra.val = 0 ↔ held.val + incoming.val ≤ capacity.val) ∧
      held.val + extra.val ≤ limit.val ∧
      (0 < extra.val →
        incoming.val ≤ extra.val ∧
        held.val + extra.val = min limit.val (max (held.val + incoming.val) (capacity.val * 2))) := by
  have room := double_fits
  obtain ⟨needed, sum, value⟩ := spec_imp_exists
    (UScalar.add_spec (x := held) (y := incoming) (by omega))
  simp only [additional, sum, bind_tc_ok, UScalar.le_equiv]
  by_cases enough : needed.val ≤ capacity.val
  · refine ⟨0#usize, by rw [if_pos enough], ?_⟩
    rw [show (0#usize).val = 0 from rfl]
    omega
  obtain ⟨twice, double, dv⟩ := spec_imp_exists
    (UScalar.mul_spec (x := capacity) (y := 2#usize) (by
      rw [show (2#usize).val = 2 from rfl]; omega))
  rw [show (2#usize).val = 2 from rfl] at dv
  simp only [if_neg enough, double, bind_tc_ok, gt_iff_lt, UScalar.lt_equiv]
  have target : ∃ t, (if limit.val < twice.val then ok limit
      else if twice.val < needed.val then ok needed else ok twice) = ok t ∧
      t.val = min limit.val (max needed.val twice.val) := by
    split_ifs <;> exact ⟨_, rfl, by omega⟩
  obtain ⟨target, plan, size⟩ := target
  obtain ⟨extra, sub, ev, _⟩ := spec_imp_exists
    (UScalar.sub_spec (x := target) (y := held) (by omega))
  refine ⟨extra, by simp only [plan, bind_tc_ok, sub], ?_⟩
  omega

/-- info: 'Anna.Growth.additional_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms additional_exact

/-- Reusing an adequate buffer requests nothing, even if its capacity
    exceeds the current frame length. -/
theorem reuse (held incoming capacity limit : Std.Usize)
    (fits : held.val + incoming.val ≤ limit.val) (bounded : limit.val ≤ sliceMax.val)
    (enough : held.val + incoming.val ≤ capacity.val) :
    ∃ extra, additional held incoming capacity limit = ok extra ∧ extra.val = 0 := by
  obtain ⟨extra, run, iff, _⟩ := additional_exact held incoming capacity limit (by omega) fits bounded
  exact ⟨extra, run, iff.mpr enough⟩

/-- info: 'Anna.Growth.reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reuse

/-- The allocator preserves the held bytes on a successful reservation.
    The following write is the one used for line and frame pieces. -/
def Appended (held piece out : Slice Std.U8) : Prop :=
  append_reserved ⟨held.val, held.property⟩ piece = ok ⟨out.val, out.property⟩

theorem append_iff (held piece out : Slice Std.U8) :
    Appended held piece out ↔ out.val = held.val ++ piece.val := by
  obtain ⟨copy, cloned, same⟩ := spec_imp_exists
    (Slice.clone_spec (s := piece) (clone := core.clone.CloneU8.clone) (by intros; rfl))
  subst copy
  unfold Appended append_reserved alloc.vec.Vec.extend_from_slice
  split
  · split
    · rename_i copied h
      have eq : copied = piece := Result.ok.inj (h.symm.trans cloned)
      subst copied
      constructor
      · intro h
        exact (congrArg Subtype.val (Result.ok.inj h)).symm
      · intro h
        exact congrArg Result.ok (Subtype.ext h.symm)
    · rename_i h
      rw [cloned] at h
      contradiction
    · rename_i h
      rw [cloned] at h
      contradiction
  · rename_i overflow
    change ¬ held.val.length + piece.val.length ≤ Usize.max at overflow
    constructor
    · intro h; cases h
    · intro h
      exact False.elim (overflow (by rw [← List.length_append, ← h]; exact out.property))

/-- info: 'Anna.Growth.append_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms append_iff

/-- A bounded write always produces the concatenation in the vector model. -/
theorem append_exact (held : alloc.vec.Vec Std.U8) (piece : Slice Std.U8)
    (fits : held.val.length + piece.val.length ≤ sliceMax.val) :
    ∃ out, append_reserved held piece = ok out ∧ out.val = held.val ++ piece.val := by
  let out : Slice Std.U8 := ⟨held.val ++ piece.val, by rw [List.length_append]; scalar_tac⟩
  exact ⟨_, (append_iff held.deref piece out).mpr rfl, rfl⟩

/-- info: 'Anna.Growth.append_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms append_exact

end Anna.Growth
