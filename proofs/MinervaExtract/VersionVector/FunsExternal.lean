/- Executable primitive models for selected `VersionVector` operations.

   These definitions replace Aeneas's external-function template. They make
   merge and prefix decoding executable over the list carrier in TypesExternal.
   Collection and slice correspondence remain separately named boundaries. -/
import Aeneas
import ResultModel
import OptionModel
import SliceModel
import VersionVector.Types

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

set_option linter.dupNamespace false

/-- Availability is outside the functional model. A successful model
    reservation preserves the vector value observed by the encoder. -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::try_reserve_exact"]
def alloc.vec.Vec.try_reserve_exact {T : Type} (_A : Type)
    (vector : alloc.vec.Vec T) (_additional : Std.Usize) :
    Result ((core.result.Result Unit alloc.collections.TryReserveError) ×
      alloc.vec.Vec T) :=
  ok (.Ok (), vector)

namespace VersionVector.CollectionModel

open alloc.collections.btree.map
open alloc.collections.btree.map.entry

/-- Split a sorted entry list at `key`, retaining the insertion position when
    the key is absent. -/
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

/-- Borrowed lookup over the ordered entry observation. -/
def lookup (borrow : core.borrow.Borrow K Q) (ord : core.cmp.Ord Q)
    (query : Q) : List (K × V) → Result (Option V)
  | [] => ok none
  | (heldKey, heldValue) :: rest => do
      let held ← borrow.borrow heldKey
      let ordering ← ord.cmp query held
      match ordering with
      | .lt => ok none
      | .eq => ok (some heldValue)
      | .gt => lookup borrow ord query rest

/-- Reassemble a map after the generated entry protocol has finished. -/
def rebuild : entry.Entry K V A → BTreeMap K V A
  | .Vacant cursor =>
      { entries := cursor.before ++ cursor.after }
  | .Occupied cursor =>
      { entries := cursor.before ++ (cursor.key, cursor.value) :: cursor.after }

end VersionVector.CollectionModel

open VersionVector.CollectionModel

@[rust_fun "core::borrow::{core::borrow::Borrow<@T, @T>}::borrow"]
def core.borrow.Borrow.Blanket.borrow {T : Type} (value : T) : Result T :=
  ok value

@[rust_fun "core::option::{core::option::Option<&'0 @T>}::copied"]
def core.option.OptionShared0T.copied
    {T : Type} (_copy : core.marker.Copy T) (value : Option T) :
    Result (Option T) :=
  ok value

@[rust_fun
  "alloc::collections::btree::map::{impl core::clone::Clone for alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::clone"]
def alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone
    {K : Type} {V : Type} {A : Type} (_cloneK : core.clone.Clone K)
    (_cloneV : core.clone.Clone V) (_cloneA : core.clone.Clone A)
    (map : alloc.collections.btree.map.BTreeMap K V A) :
    Result (alloc.collections.btree.map.BTreeMap K V A) :=
  ok map

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, alloc::alloc::Global>}::new"]
def alloc.collections.btree.map.BTreeMapKVGlobal.new
    (K V : Type) : Result (alloc.collections.btree.map.BTreeMap K V Global) :=
  ok { entries := [] }

@[rust_fun
  "alloc::collections::btree::map::{core::default::Default<alloc::collections::btree::map::BTreeMap<@K, @V, alloc::alloc::Global>>}::default"]
def alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default
    (K V : Type) : Result (alloc.collections.btree.map.BTreeMap K V Global) :=
  ok { entries := [] }

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::get"]
def alloc.collections.btree.map.BTreeMap.get
    {K : Type} {V : Type} {A : Type} {Q : Type}
    (_cloneA : core.clone.Clone A) (borrow : core.borrow.Borrow K Q)
    (_ordK : core.cmp.Ord K) (ordQ : core.cmp.Ord Q)
    (map : alloc.collections.btree.map.BTreeMap K V A) (query : Q) :
    Result (Option V) :=
  lookup borrow ordQ query map.entries

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::len"]
def alloc.collections.btree.map.BTreeMap.len
    {K : Type} {V : Type} {A : Type} (_cloneA : core.clone.Clone A)
    (map : alloc.collections.btree.map.BTreeMap K V A) : Result Std.Usize :=
  if within : map.entries.length ≤ Std.Usize.max then
    ok (Std.Usize.ofNatCore map.entries.length (by scalar_tac))
  else
    fail maximumSizeExceeded

def UScalar.saturating_mul {ty : UScalarTy}
    (left right : UScalar ty) : UScalar ty :=
  ⟨BitVec.ofNat _ (min (UScalar.max ty) (left.val * right.val))⟩

@[rust_fun "core::num::{usize}::saturating_mul"]
def core.num.Usize.saturating_mul
    (left right : Std.Usize) : Result Std.Usize :=
  ok (UScalar.saturating_mul left right)

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::insert"]
def alloc.collections.btree.map.BTreeMap.insert
    {K : Type} {V : Type} {A : Type} (_cloneA : core.clone.Clone A)
    (ord : core.cmp.Ord K)
    (map : alloc.collections.btree.map.BTreeMap K V A) (key : K) (value : V) :
    Result ((Option V) × alloc.collections.btree.map.BTreeMap K V A) := do
  let (before, found, after) ← seek ord key map.entries
  ok (found, { entries := before ++ (key, value) :: after })

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::entry"]
def alloc.collections.btree.map.BTreeMap.entry
    {K : Type} {V : Type} {A : Type} (_cloneA : core.clone.Clone A)
    (ord : core.cmp.Ord K)
    (map : alloc.collections.btree.map.BTreeMap K V A) (key : K) :
    Result ((alloc.collections.btree.map.entry.Entry K V A) ×
      (alloc.collections.btree.map.entry.Entry K V A →
        alloc.collections.btree.map.BTreeMap K V A)) := do
  let (before, found, after) ← seek ord key map.entries
  let cursor : alloc.collections.btree.map.entry.Entry K V A :=
    match found with
    | none => .Vacant { before := before, key := key, after := after }
    | some value =>
        .Occupied { before := before, key := key, value := value, after := after }
  ok (cursor, rebuild)

/- The consumed vacant cursor's backward fragment retains the inserted row
   in its suffix for the existing rebuild. This is a value model; native
   cursor, loan, allocation and lifecycle adequacy remain independent. -/
@[rust_fun
  "alloc::collections::btree::map::entry::{alloc::collections::btree::map::entry::VacantEntry<'a, @K, @V, @A>}::insert"]
def alloc.collections.btree.map.entry.VacantEntry.insert
    {K V A : Type} (_ord : core.cmp.Ord K) (_cloneA : core.clone.Clone A)
    (cursor : alloc.collections.btree.map.entry.VacantEntry K V A) (value : V) :
    Result (V × (V → alloc.collections.btree.map.entry.VacantEntry K V A)) :=
  ok (value, fun returned => { cursor with after := (cursor.key, returned) :: cursor.after })

@[rust_fun
  "alloc::collections::btree::map::entry::{alloc::collections::btree::map::entry::OccupiedEntry<'a, @K, @V, @A>}::get"]
def alloc.collections.btree.map.entry.OccupiedEntry.get
    {K V A : Type} (_ord : core.cmp.Ord K) (_cloneA : core.clone.Clone A)
    (cursor : alloc.collections.btree.map.entry.OccupiedEntry K V A) : Result V :=
  ok cursor.value

@[rust_fun
  "alloc::collections::btree::map::entry::{alloc::collections::btree::map::entry::OccupiedEntry<'a, @K, @V, @A>}::insert"]
def alloc.collections.btree.map.entry.OccupiedEntry.insert
    {K V A : Type} (_ord : core.cmp.Ord K) (_cloneA : core.clone.Clone A)
    (cursor : alloc.collections.btree.map.entry.OccupiedEntry K V A) (value : V) :
    Result (V × alloc.collections.btree.map.entry.OccupiedEntry K V A ×
      (alloc.collections.btree.map.entry.OccupiedEntry K V A →
        alloc.collections.btree.map.entry.OccupiedEntry K V A)) :=
  ok (cursor.value, { cursor with value := value }, id)

@[rust_fun
  "alloc::collections::btree::map::entry::{alloc::collections::btree::map::entry::Entry<'a, @K, @V, @A>}::and_modify"]
def alloc.collections.btree.map.entry.Entry.and_modify
    {K : Type} {V : Type} {A : Type} {F : Type}
    (_ord : core.cmp.Ord K) (_cloneA : core.clone.Clone A)
    (fnOnce : core.ops.function.FnOnce F V V)
    (cursor : alloc.collections.btree.map.entry.Entry K V A) (f : F) :
    Result ((alloc.collections.btree.map.entry.Entry K V A) ×
      (alloc.collections.btree.map.entry.Entry K V A →
        alloc.collections.btree.map.entry.Entry K V A)) :=
  match cursor with
  | .Vacant vacant => ok (.Vacant vacant, id)
  | .Occupied occupied => do
      let value ← fnOnce.call_once f occupied.value
      ok (.Occupied { occupied with value := value }, id)

@[rust_fun
  "alloc::collections::btree::map::entry::{alloc::collections::btree::map::entry::Entry<'a, @K, @V, @A>}::or_insert"]
def alloc.collections.btree.map.entry.Entry.or_insert
    {K : Type} {V : Type} {A : Type} (_ord : core.cmp.Ord K)
    (_cloneA : core.clone.Clone A)
    (cursor : alloc.collections.btree.map.entry.Entry K V A) (default : V) :
    Result (V × (V → alloc.collections.btree.map.entry.Entry K V A)) :=
  match cursor with
  | .Vacant vacant =>
      ok (default, fun value => .Occupied {
        before := vacant.before
        key := vacant.key
        value := value
        after := vacant.after
      })
  | .Occupied occupied =>
      ok (occupied.value, fun value => .Occupied { occupied with value := value })

@[rust_fun
  "alloc::collections::btree::map::{impl core::iter::traits::collect::IntoIterator<(&'a K, &'a V), alloc::collections::btree::map::Iter<'a, K, V>> for &'a alloc::collections::btree::map::BTreeMap<K, V, A>}::into_iter"]
def SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
    {K : Type} {V : Type} {A : Type} (_cloneA : core.clone.Clone A)
    (map : alloc.collections.btree.map.BTreeMap K V A) :
    Result (alloc.collections.btree.map.Iter K V) :=
  ok { remaining := map.entries }

@[rust_fun
  "alloc::collections::btree::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for alloc::collections::btree::map::Iter<'a, K, V>}::next"]
def alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
    {K : Type} {V : Type}
    (iter : alloc.collections.btree.map.Iter K V) :
    Result ((Option (K × V)) × alloc.collections.btree.map.Iter K V) :=
  match iter.remaining with
  | [] => ok (none, iter)
  | pair :: rest => ok (some pair, { remaining := rest })
