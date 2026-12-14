/- Exact byte-vector extension shared by generated encoder proofs. -/
import Aeneas.Std.Vec

open Aeneas Aeneas.Std Result WP

namespace MinervaExtract.ByteVec

/-- Extending within the modeled capacity appends the source bytes exactly. -/
theorem extendFromSlice_exact (out : alloc.vec.Vec Std.U8)
    (suffix : Slice Std.U8)
    (within : out.val.length + suffix.val.length ≤ Std.Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out suffix
      ⦃ next => next.val = out.val ++ suffix.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  split
  · have cloned : ∀ byte ∈ suffix.val,
        core.clone.CloneU8.clone byte = ok byte := by
      intro byte member
      simp
    split
    · rename_i copy copied
      have same := Slice.clone_spec cloned
      rw [copied] at same
      simp only [WP.spec_ok] at same
      subst copy
      rfl
    · rename_i error refused
      have impossible := Slice.clone_spec cloned
      rw [refused] at impossible
      simp at impossible
    · rename_i diverged
      have impossible := Slice.clone_spec cloned
      rw [diverged] at impossible
      simp at impossible
  · rename_i outside
    simp only [alloc.vec.Vec.length, Slice.length] at outside
    exact (outside within).elim

end MinervaExtract.ByteVec

/-- info: 'MinervaExtract.ByteVec.extendFromSlice_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.ByteVec.extendFromSlice_exact
