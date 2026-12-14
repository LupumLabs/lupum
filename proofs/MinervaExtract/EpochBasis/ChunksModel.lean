/- Borrowed chunk iteration retains a bounded suffix and a positive width. -/
import Aeneas

open Aeneas Aeneas.Std Result

@[rust_type "core::slice::iter::Chunks"]
structure core.slice.iter.Chunks (T : Type) where
  remaining : Slice T
  width : Std.Usize
  positive : 0 < width.val

@[rust_fun "core::slice::{[@T]}::chunks"]
def core.slice.Slice.chunks {T : Type} (values : Slice T) (width : Std.Usize) :
    Result (core.slice.iter.Chunks T) :=
  if positive : 0 < width.val then ok ⟨values, width, positive⟩ else fail .panic

@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Chunks<'a, @T>, &'a [@T]>}::next"]
def core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
    {T : Type} (chunks : core.slice.iter.Chunks T) :
    Result (Option (Slice T) × core.slice.iter.Chunks T) :=
  if chunks.remaining.val.isEmpty then ok (none, chunks)
  else
    let part : Slice T := ⟨chunks.remaining.val.take chunks.width.val, by
      have bound := chunks.remaining.property
      simp only [List.length_take]
      omega⟩
    let rest : Slice T := ⟨chunks.remaining.val.drop chunks.width.val, by
      have bound := chunks.remaining.property
      simp only [List.length_drop]
      omega⟩
    ok (some part, { chunks with remaining := rest })

namespace EpochBasis.ChunksModel

theorem create_spec {T : Type} (values : Slice T) (width : Std.Usize)
    (positive : 0 < width.val) :
    core.slice.Slice.chunks values width
      ⦃ chunks => chunks.remaining = values ∧ chunks.width = width ⦄ := by
  simp [core.slice.Slice.chunks, positive]

theorem zero_refuses {T : Type} (values : Slice T) :
    core.slice.Slice.chunks values 0#usize = fail .panic := by
  simp [core.slice.Slice.chunks]

/-- Each nonempty read partitions the exact suffix and strictly decreases it. -/
theorem next_spec {T : Type} (chunks : core.slice.iter.Chunks T) :
    core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next chunks
      ⦃ result => result.2.width = chunks.width ∧
        match result.1 with
        | none => chunks.remaining.val = [] ∧ result.2 = chunks
        | some part =>
            part.val ++ result.2.remaining.val = chunks.remaining.val ∧
            part.val.length = min chunks.width.val chunks.remaining.val.length ∧
            0 < part.val.length ∧
            result.2.remaining.val.length < chunks.remaining.val.length ⦄ := by
  unfold core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
  split
  · rename_i empty
    simpa using empty
  · rename_i nonempty
    simp only [List.take_append_drop, List.length_take, List.length_drop,
      WP.spec_ok, true_and]
    have positive := chunks.positive
    have nonempty : 0 < chunks.remaining.val.length := by
      cases h : chunks.remaining.val <;> simp_all
    omega

end EpochBasis.ChunksModel

/-- info: 'EpochBasis.ChunksModel.create_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EpochBasis.ChunksModel.create_spec

/-- info: 'EpochBasis.ChunksModel.zero_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ChunksModel.zero_refuses

/-- info: 'EpochBasis.ChunksModel.next_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ChunksModel.next_spec
