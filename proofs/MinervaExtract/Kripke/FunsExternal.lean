/- Executable models for the three `alloc::vec` operations the explorer
   reaches. Availability is outside the functional model: a reservation
   succeeds and leaves the vector unchanged, so the model never takes the
   `Stop::Allocation` branch. `swap_remove` is Rust's documented transition,
   stated over the list carrier: the removed slot takes the last element and
   the length drops by one. These are models of the primitive collection
   contracts, not proofs about `alloc`. Path admission reuses the shared
   executable `Option::ok_or` conversion. View admission consumes the shared
   owned-array iterator model and root lookup reuses Boolean selection. -/
import Aeneas
import OptionModel
import Kripke.Types
import ArrayIntoIterModel
import BoolModel

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

set_option linter.dupNamespace false

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::try_reserve"]
def alloc.vec.Vec.try_reserve {T : Type} (_A : Type)
    (vector : alloc.vec.Vec T) (_additional : Std.Usize) :
    Result ((core.result.Result Unit alloc.collections.TryReserveError) ×
      alloc.vec.Vec T) :=
  ok (.Ok (), vector)

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::try_reserve_exact"]
def alloc.vec.Vec.try_reserve_exact {T : Type} (_A : Type)
    (vector : alloc.vec.Vec T) (_additional : Std.Usize) :
    Result ((core.result.Result Unit alloc.collections.TryReserveError) ×
      alloc.vec.Vec T) :=
  ok (.Ok (), vector)

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::swap_remove"]
def alloc.vec.Vec.swap_remove
    {T : Type} (_A : Type) (v : alloc.vec.Vec T) (index : Std.Usize) :
    Result (T × alloc.vec.Vec T) :=
  if h : index.val < v.length then
    ok (v.val[index.val],
      ⟨(v.val.set index.val (v.val.getLast (by
          intro empty
          simp [empty] at h))).dropLast,
        by have := v.property; simp; omega⟩)
  else
    fail .arrayOutOfBounds
