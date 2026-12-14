/- Executable forward moves from an owned fixed array, without a Clone bound.
   Native allocation, unwinding and destruction remain outside this model. -/
import Aeneas

open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

/-- Owned elements remaining in their original order. -/
structure MinervaExtract.ArrayIntoIterModel.Iterator (T : Type) where
  remaining : List T

/-- The source length is phantom once iteration has begun. -/
@[reducible, rust_type "core::array::iter::IntoIter"]
def core.array.iter.IntoIter (T : Type) (_N : Std.Usize) : Type :=
  MinervaExtract.ArrayIntoIterModel.Iterator T

@[rust_fun
  "core::array::iter::{core::iter::traits::collect::IntoIterator<[@T; @N], @T, core::array::iter::IntoIter<@T, @N>>}::into_iter"]
def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
    {T : Type} {N : Std.Usize} (array : Array T N) :
    Result (core.array.iter.IntoIter T N) :=
  ok { remaining := array.val }

@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::next"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
    {T : Type} (iter : MinervaExtract.ArrayIntoIterModel.Iterator T) :
    Result (Option T × MinervaExtract.ArrayIntoIterModel.Iterator T) :=
  match iter.remaining with
  | [] => ok (none, iter)
  | value :: rest => ok (some value, { remaining := rest })
