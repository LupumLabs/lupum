/- Executable checked-slice views shared by generated parser contacts. -/
import Aeneas

open Aeneas Aeneas.Std Result ControlFlow Error

set_option linter.dupNamespace false

namespace MinervaExtract.SliceModel

/-- Compares needle elements on the left, as in Rust's slice equality. -/
def isPrefix {T : Type} (equal : core.cmp.PartialEq T T) :
    List T → List T → Result Bool
  | [], _ => ok true
  | _ :: _, [] => ok false
  | x :: xs, y :: ys => do
      let same ← equal.eq x y
      if same then isPrefix equal xs ys else ok false

def takeView (slice : Slice T) (splitAt : Std.Usize)
    (_within : splitAt.val ≤ slice.length) : Slice T :=
  ⟨slice.val.take splitAt.val, by
    have bound := slice.property
    exact Nat.le_trans (List.length_take_le' splitAt.val slice.val) bound⟩

def dropView (slice : Slice T) (splitAt : Std.Usize) : Slice T :=
  ⟨slice.val.drop splitAt.val, by
    have bound := slice.property
    simp only [List.length_drop]
    omega⟩

def chunk (slice : Slice T) (width : Std.Usize)
    (within : width.val ≤ slice.length) : Array T width :=
  ⟨slice.val.take width.val, by simp [List.length_take, within]⟩

end MinervaExtract.SliceModel

open MinervaExtract.SliceModel

@[rust_fun "core::slice::{[@T]}::starts_with"]
def core.slice.Slice.starts_with {T : Type} (equal : core.cmp.PartialEq T T)
    (value needle : Slice T) : Result Bool :=
  if needle.val.length ≤ value.val.length then
    isPrefix equal needle.val value.val
  else
    ok false

@[rust_fun "core::slice::{[@T]}::split_at_checked"]
def core.slice.Slice.split_at_checked
    {T : Type} (slice : Slice T) (splitAt : Std.Usize) :
    Result (Option ((Slice T) × (Slice T))) :=
  if within : splitAt.val ≤ slice.length then
    ok (some (takeView slice splitAt within, dropView slice splitAt))
  else
    ok none

@[rust_fun "core::slice::{[@T]}::split_first_chunk"]
def core.slice.Slice.split_first_chunk
    {T : Type} (width : Std.Usize) (slice : Slice T) :
    Result (Option ((Array T width) × (Slice T))) :=
  if within : width.val ≤ slice.length then
    ok (some (chunk slice width within, dropView slice width))
  else
    ok none

theorem MinervaExtract.SliceModel.splitFirstChunk_rest_length
    (width : Std.Usize) (slice rest : Slice T) (chunk : Array T width)
    (split : core.slice.Slice.split_first_chunk width slice =
      ok (some (chunk, rest))) :
    rest.length + width.val = slice.length := by
  unfold core.slice.Slice.split_first_chunk at split
  split at split
  · rename_i within
    change width.val ≤ slice.val.length at within
    rcases split with ⟨_, restEq⟩
    change (slice.val.drop width.val).length + width.val = slice.val.length
    simp only [List.length_drop]
    omega
  · simp at split

theorem MinervaExtract.SliceModel.splitFirstChunk_decompose
    (width : Std.Usize) (slice rest : Slice T) (chunk : Array T width)
    (split : core.slice.Slice.split_first_chunk width slice =
      ok (some (chunk, rest))) :
    slice.val = chunk.val ++ rest.val := by
  unfold core.slice.Slice.split_first_chunk at split
  split at split
  · rename_i within
    rcases split with ⟨rfl, rfl⟩
    simp [chunk, dropView, List.take_append_drop]
  · simp at split

theorem MinervaExtract.SliceModel.splitAtChecked_decompose
    (slice first rest : Slice T) (splitAt : Std.Usize)
    (split : core.slice.Slice.split_at_checked slice splitAt =
      ok (some (first, rest))) :
    first.length = splitAt.val ∧ slice.val = first.val ++ rest.val := by
  unfold core.slice.Slice.split_at_checked at split
  split at split
  · rename_i within
    rcases split with ⟨rfl, rfl⟩
    constructor
    · simp [takeView, within]
    · simp [takeView, dropView, List.take_append_drop]
  · simp at split

/-- info: 'MinervaExtract.SliceModel.splitFirstChunk_rest_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.SliceModel.splitFirstChunk_rest_length

/-- info: 'MinervaExtract.SliceModel.splitFirstChunk_decompose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.SliceModel.splitFirstChunk_decompose

/-- info: 'MinervaExtract.SliceModel.splitAtChecked_decompose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.SliceModel.splitAtChecked_decompose
