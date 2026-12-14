/- Executable frame carriers for the extracted Epoch latch contact. -/
import CollectionModel
import Span.TypesExternal
import VersionVector.TypesExternal

open Aeneas Aeneas.Std Result ControlFlow Error

set_option linter.dupNamespace false

/-- Nonzero configured horizon carried through adoption and rehydration. -/
@[rust_type "core::num::niche_types::NonZeroUsizeInner"]
def core.num.niche_types.NonZeroUsizeInner : Type :=
  { x : Std.Usize // x.val ≠ 0 }

instance nonZeroModelUsize : MinervaExtract.NonZeroModel Std.Usize
    core.num.niche_types.NonZeroUsizeInner where
  denote x := x.val
  mk? value := if h : value.val = 0 then none else some ⟨value, h⟩
  ble left right := decide (left.val.val ≤ right.val.val)
  bgt left right := decide (right.val.val < left.val.val)
  beq left right := decide (left.val.val = right.val.val)
  cmp left right :=
    if left.val.val < right.val.val then .lt
    else if left.val.val = right.val.val then .eq
    else .gt
  min left right := if left.val.val ≤ right.val.val then left else right
  max left right := if right.val.val < left.val.val then left else right

/-- Remaining value iteration schedule. -/
@[rust_type "alloc::collections::btree::map::Values"]
structure alloc.collections.btree.map.Values (_K : Type) (V : Type) where
  remaining : List V

/-- Opaque lineage frame carried through adoption unchanged. -/
@[rust_type "alloc::collections::vec_deque::VecDeque"]
structure alloc.collections.vec_deque.VecDeque
    (T : Type) (_A : Type) where
  entries : List T
