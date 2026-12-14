/- Release collection models share FIFO's ordered-entry observation.
   `swap_remove` replaces the selected slot with the final element and
   shortens the list. Native `alloc` correspondence remains external. -/
import Aeneas
import Ideal.Types
import OptionModel

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

set_option linter.dupNamespace false

namespace Ideal.CollectionModel

/-- Borrowed lookup over the ordered entry observation. -/
def lookup (borrow : core.borrow.Borrow K Q) (ord : core.cmp.Ord Q)
    (query : Q) : List (K × V) → Result (Option V)
  | [] => ok none
  | (heldKey, heldValue) :: rest => do
      let heldQuery ← borrow.borrow heldKey
      let ordering ← ord.cmp query heldQuery
      match ordering with
      | .eq => ok (some heldValue)
      | .lt => ok none
      | .gt => lookup borrow ord query rest

/-- Split a sorted entry list at `key`, retaining its insertion position. -/
def seek (ord : core.cmp.Ord K) (key : K) :
    List (K × V) → Result (List (K × V) × Option V × List (K × V))
  | [] => ok ([], none, [])
  | pair@(heldKey, heldValue) :: rest => do
      let ordering ← ord.cmp key heldKey
      match ordering with
      | .lt => ok ([], none, pair :: rest)
      | .eq => ok ([], some heldValue, rest)
      | .gt =>
          let (before, found, after) ← seek ord key rest
          ok (pair :: before, found, after)

end Ideal.CollectionModel

@[rust_fun "core::borrow::{core::borrow::Borrow<@T, @T>}::borrow"]
def core.borrow.Borrow.Blanket.borrow {T : Type} (value : T) : Result T :=
  ok value

@[rust_fun "core::option::{core::option::Option<&'0 @T>}::copied"]
def core.option.OptionShared0T.copied
    {T : Type} (_copy : core.marker.Copy T) (value : Option T) :
    Result (Option T) :=
  ok value

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::get"]
def alloc.collections.btree.map.BTreeMap.get
    {K : Type} {V : Type} {A : Type} {Q : Type} (_cloneA :
    core.clone.Clone A) (borrow : core.borrow.Borrow K Q)
    (_ordK : core.cmp.Ord K) (ordQ : core.cmp.Ord Q)
    (map : alloc.collections.btree.map.BTreeMap K V A) (query : Q) :
    Result (Option V) :=
  Ideal.CollectionModel.lookup borrow ordQ query map.entries

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::insert"]
def alloc.collections.btree.map.BTreeMap.insert
    {K : Type} {V : Type} {A : Type} (_cloneA : core.clone.Clone A)
    (ord : core.cmp.Ord K)
    (map : alloc.collections.btree.map.BTreeMap K V A) (key : K) (value : V) :
    Result ((Option V) × alloc.collections.btree.map.BTreeMap K V A) := do
  let (before, found, after) ← Ideal.CollectionModel.seek ord key map.entries
  ok (found, { entries := before ++ (key, value) :: after })

@[rust_fun
  "alloc::collections::btree::map::{core::default::Default<alloc::collections::btree::map::BTreeMap<@K, @V, alloc::alloc::Global>>}::default"]
def alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default
    (K : Type) (V : Type) :
    Result (alloc.collections.btree.map.BTreeMap K V Global) :=
  ok { entries := [] }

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
