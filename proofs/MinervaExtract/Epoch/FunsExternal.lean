/- Executable primitive and collection models for the Epoch latch contact. -/
import CollectionModel
import Aeneas
import Epoch.Types
import ResultModel
import OptionModel
import Span.Model

open Aeneas Aeneas.Std Result ControlFlow Error
open MinervaExtract (NonZeroModel)
open minerva

set_option linter.dupNamespace false

@[rust_fun "core::borrow::{core::borrow::Borrow<@T, @T>}::borrow"]
def core.borrow.Borrow.Blanket.borrow {T : Type} (value : T) : Result T :=
  ok value

@[rust_fun
  "core::num::nonzero::{core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>}::new"]
def core.num.nonzero.NonZero.new
    {T : Type} {Clause0_NonZeroInner : Type} (_zeroable :
    core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    [model : NonZeroModel T Clause0_NonZeroInner] (value : T) :
    Result (Option (core.num.nonzero.NonZero T Clause0_NonZeroInner)) :=
  ok (model.mk? value)

@[rust_fun
  "core::option::{core::default::Default<core::option::Option<@T>>}::default"]
def core.option.Option.Insts.CoreDefaultDefault.default
    (_type : Type) : Result (Option _type) :=
  ok none

@[rust_fun
  "core::num::niche_types::{core::clone::Clone<core::num::niche_types::NonZeroU64Inner>}::clone"]
def core.num.niche_types.NonZeroU64Inner.Insts.CoreCloneClone.clone
    (value : core.num.niche_types.NonZeroU64Inner) :
    Result core.num.niche_types.NonZeroU64Inner :=
  ok value

@[rust_fun
  "core::num::niche_types::{core::clone::Clone<core::num::niche_types::NonZeroUsizeInner>}::clone"]
def core.num.niche_types.NonZeroUsizeInner.Insts.CoreCloneClone.clone
    (value : core.num.niche_types.NonZeroUsizeInner) :
    Result core.num.niche_types.NonZeroUsizeInner :=
  ok value

@[rust_fun
  "core::num::nonzero::{core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>}::get"]
def core.num.nonzero.NonZero.get
    {T : Type} {Clause0_NonZeroInner : Type} (_zeroable :
    core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    [model : NonZeroModel T Clause0_NonZeroInner]
    (value : core.num.nonzero.NonZero T Clause0_NonZeroInner) : Result T :=
  ok (model.denote value)

@[rust_fun
  "core::convert::num::{core::convert::TryFrom<usize, u64, core::num::error::TryFromIntError>}::try_from"]
def U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
    (value : Std.Usize) :
    Result (core.result.Result Std.U64 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U64 value

@[rust_fun
  "core::num::nonzero::{core::cmp::PartialEq<core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>, core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>>}::eq"]
def core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq
    {T : Type} {Clause0_NonZeroInner : Type} (_zeroable :
    core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    [model : NonZeroModel T Clause0_NonZeroInner] (_partialEq :
    core.cmp.PartialEq T T)
    (left right : core.num.nonzero.NonZero T Clause0_NonZeroInner) :
    Result Bool :=
  ok (model.beq left right)

@[rust_fun
  "core::num::nonzero::{core::cmp::Ord<core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>>}::cmp"]
def core.num.nonzero.NonZero.Insts.CoreCmpOrd.cmp
    {T : Type} {Clause0_NonZeroInner : Type} (_zeroable :
    core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    [model : NonZeroModel T Clause0_NonZeroInner] (_ord : core.cmp.Ord T)
    (left right : core.num.nonzero.NonZero T Clause0_NonZeroInner) :
    Result Ordering :=
  ok (model.cmp left right)

@[rust_fun "core::option::{core::option::Option<&'0 @T>}::copied"]
def core.option.OptionShared0T.copied
    {T : Type} (_copy : core.marker.Copy T) (value : Option T) :
    Result (Option T) :=
  ok value

@[rust_fun "core::tuple::{core::cmp::PartialOrd<(@U, @T), (@U, @T)>}::ge"]
def Pair.Insts.CoreCmpPartialOrdPair.ge
    {U T : Type} (partialOrdU : core.cmp.PartialOrd U U)
    (partialOrdT : core.cmp.PartialOrd T T)
    (left right : U × T) : Result Bool := do
  let ordering ← partialOrdU.partial_cmp left.1 right.1
  match ordering with
  | none => ok false
  | some .lt => ok false
  | some .gt => ok true
  | some .eq =>
      core.cmp.PartialOrd.ge.default partialOrdT.partial_cmp left.2 right.2

namespace Epoch.CollectionModel

open alloc.collections.btree.map
open alloc.collections.btree.map.entry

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

def seekBorrowed (borrow : core.borrow.Borrow K Q) (ord : core.cmp.Ord Q)
    (query : Q) :
    List (K × V) → Result (List (K × V) × Option (K × V) × List (K × V))
  | [] => ok ([], none, [])
  | pair@(heldKey, _) :: rest => do
      let heldQuery ← borrow.borrow heldKey
      let ordering ← ord.cmp query heldQuery
      match ordering with
      | .lt => ok ([], none, pair :: rest)
      | .eq => ok ([], some pair, rest)
      | .gt =>
          let (before, found, after) ← seekBorrowed borrow ord query rest
          ok (pair :: before, found, after)

def rebuild : entry.Entry K V A → BTreeMap K V A
  | .Vacant cursor =>
      { entries := cursor.before ++ cursor.after }
  | .Occupied cursor =>
      { entries := cursor.before ++ (cursor.key, cursor.value) :: cursor.after }

def containsBorrowed (borrow : core.borrow.Borrow T Q) (ord : core.cmp.Ord Q)
    (query : Q) : List T → Result Bool
  | [] => ok false
  | held :: rest => do
      let heldQuery ← borrow.borrow held
      let ordering ← ord.cmp query heldQuery
      match ordering with
      | .lt => ok false
      | .eq => ok true
      | .gt => containsBorrowed borrow ord query rest

end Epoch.CollectionModel

open Epoch.CollectionModel

@[rust_fun
  "alloc::collections::btree::map::{impl core::clone::Clone for alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::clone"]
def alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone
    {K V A : Type} (_cloneK : core.clone.Clone K)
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
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::len"]
def alloc.collections.btree.map.BTreeMap.len
    {K V A : Type} (_cloneA : core.clone.Clone A)
    (map : alloc.collections.btree.map.BTreeMap K V A) : Result Std.Usize :=
  if within : map.entries.length ≤ Std.Usize.max then
    ok (Std.Usize.ofNatCore map.entries.length (by scalar_tac))
  else
    fail maximumSizeExceeded

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::contains_key"]
def alloc.collections.btree.map.BTreeMap.contains_key
    {K V A Q : Type} (_cloneA : core.clone.Clone A)
    (borrow : core.borrow.Borrow K Q) (_ordK : core.cmp.Ord K)
    (ordQ : core.cmp.Ord Q)
    (map : alloc.collections.btree.map.BTreeMap K V A) (query : Q) :
    Result Bool := do
  let (_, found, _) ← seekBorrowed borrow ordQ query map.entries
  ok found.isSome

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::get"]
def alloc.collections.btree.map.BTreeMap.get
    {K V A Q : Type} (_cloneA : core.clone.Clone A)
    (borrow : core.borrow.Borrow K Q) (_ordK : core.cmp.Ord K)
    (ordQ : core.cmp.Ord Q)
    (map : alloc.collections.btree.map.BTreeMap K V A) (query : Q) :
    Result (Option V) := do
  let (_, found, _) ← seekBorrowed borrow ordQ query map.entries
  match found with
  | none => ok none
  | some (_, value) => ok (some value)

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::get_mut"]
def alloc.collections.btree.map.BTreeMap.get_mut
    {K V A Q : Type} (_cloneA : core.clone.Clone A)
    (borrow : core.borrow.Borrow K Q) (_ordK : core.cmp.Ord K)
    (ordQ : core.cmp.Ord Q)
    (map : alloc.collections.btree.map.BTreeMap K V A) (query : Q) :
    Result (Option V × (Option V → alloc.collections.btree.map.BTreeMap K V A)) := do
  let (before, found, after) ← seekBorrowed borrow ordQ query map.entries
  match found with
  | none => ok (none, fun _ => map)
  | some (key, value) =>
      ok (some value, fun updated =>
        match updated with
        | none => { entries := before ++ (key, value) :: after }
        | some value => { entries := before ++ (key, value) :: after })

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::remove"]
def alloc.collections.btree.map.BTreeMap.remove
    {K V A Q : Type} (_cloneA : core.clone.Clone A)
    (borrow : core.borrow.Borrow K Q) (_ordK : core.cmp.Ord K)
    (ordQ : core.cmp.Ord Q)
    (map : alloc.collections.btree.map.BTreeMap K V A) (query : Q) :
    Result (Option V × alloc.collections.btree.map.BTreeMap K V A) := do
  let (before, found, after) ← seekBorrowed borrow ordQ query map.entries
  match found with
  | none => ok (none, map)
  | some (_, value) => ok (some value, { entries := before ++ after })

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::insert"]
def alloc.collections.btree.map.BTreeMap.insert
    {K V A : Type} (_cloneA : core.clone.Clone A) (ord : core.cmp.Ord K)
    (map : alloc.collections.btree.map.BTreeMap K V A) (key : K) (value : V) :
    Result (Option V × alloc.collections.btree.map.BTreeMap K V A) := do
  let (before, found, after) ← seek ord key map.entries
  ok (found, { entries := before ++ (key, value) :: after })

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::entry"]
def alloc.collections.btree.map.BTreeMap.entry
    {K V A : Type} (_cloneA : core.clone.Clone A) (ord : core.cmp.Ord K)
    (map : alloc.collections.btree.map.BTreeMap K V A) (key : K) :
    Result (alloc.collections.btree.map.entry.Entry K V A ×
      (alloc.collections.btree.map.entry.Entry K V A →
        alloc.collections.btree.map.BTreeMap K V A)) := do
  let (before, found, after) ← seek ord key map.entries
  let cursor : alloc.collections.btree.map.entry.Entry K V A :=
    match found with
    | none => .Vacant { before := before, key := key, after := after }
    | some value =>
        .Occupied { before := before, key := key, value := value, after := after }
  ok (cursor, Epoch.CollectionModel.rebuild)

@[rust_fun
  "alloc::collections::btree::map::entry::{alloc::collections::btree::map::entry::Entry<'a, @K, @V, @A>}::and_modify"]
def alloc.collections.btree.map.entry.Entry.and_modify
    {K V A F : Type} (_ord : core.cmp.Ord K) (_cloneA : core.clone.Clone A)
    (fnOnce : core.ops.function.FnOnce F V V)
    (cursor : alloc.collections.btree.map.entry.Entry K V A) (state : F) :
    Result (alloc.collections.btree.map.entry.Entry K V A ×
      (alloc.collections.btree.map.entry.Entry K V A →
        alloc.collections.btree.map.entry.Entry K V A)) :=
  match cursor with
  | .Vacant vacant => ok (.Vacant vacant, id)
  | .Occupied occupied => do
      let value ← fnOnce.call_once state occupied.value
      ok (.Occupied { occupied with value := value }, id)

@[rust_fun
  "alloc::collections::btree::map::entry::{alloc::collections::btree::map::entry::Entry<'a, @K, @V, @A>}::or_insert"]
def alloc.collections.btree.map.entry.Entry.or_insert
    {K V A : Type} (_ord : core.cmp.Ord K) (_cloneA : core.clone.Clone A)
    (cursor : alloc.collections.btree.map.entry.Entry K V A) (default : V) :
    Result (V × (V → alloc.collections.btree.map.entry.Entry K V A)) :=
  match cursor with
  | .Vacant vacant =>
      ok (default, fun value => .Occupied {
        before := vacant.before, key := vacant.key, value := value,
        after := vacant.after })
  | .Occupied occupied =>
      ok (occupied.value, fun value => .Occupied { occupied with value := value })

@[rust_fun
  "alloc::collections::btree::map::{impl core::iter::traits::collect::IntoIterator<(&'a K, &'a V), alloc::collections::btree::map::Iter<'a, K, V>> for &'a alloc::collections::btree::map::BTreeMap<K, V, A>}::into_iter"]
def SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
    {K V A : Type} (_cloneA : core.clone.Clone A)
    (map : alloc.collections.btree.map.BTreeMap K V A) :
    Result (alloc.collections.btree.map.Iter K V) :=
  ok { remaining := map.entries }

@[rust_fun
  "alloc::collections::btree::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for alloc::collections::btree::map::Iter<'a, K, V>}::next"]
def alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
    {K V : Type} (iter : alloc.collections.btree.map.Iter K V) :
    Result (Option (K × V) × alloc.collections.btree.map.Iter K V) :=
  match iter.remaining with
  | [] => ok (none, iter)
  | pair :: rest => ok (some pair, { remaining := rest })

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::values"]
def alloc.collections.btree.map.BTreeMap.values
    {K V A : Type} (_cloneA : core.clone.Clone A)
    (map : alloc.collections.btree.map.BTreeMap K V A) :
    Result (alloc.collections.btree.map.Values K V) :=
  ok { remaining := map.entries.map Prod.snd }

@[rust_fun
  "alloc::collections::btree::map::{impl core::iter::traits::iterator::Iterator<&'a V> for alloc::collections::btree::map::Values<'a, K, V>}::next"]
def alloc.collections.btree.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next
    {K V : Type} (iter : alloc.collections.btree.map.Values K V) :
    Result (Option V × alloc.collections.btree.map.Values K V) :=
  match iter.remaining with
  | [] => ok (none, iter)
  | value :: rest => ok (some value, { remaining := rest })

@[rust_fun
  "alloc::collections::vec_deque::{core::convert::From<alloc::vec::Vec<@T, @A>, alloc::collections::vec_deque::VecDeque<@T, @A>>}::from"]
def alloc.collections.vec_deque.VecDeque.Insts.CoreConvertFromVec.from
    {T A : Type} (_allocator : Type) (values : alloc.vec.Vec T) :
    Result (alloc.collections.vec_deque.VecDeque T A) :=
  ok { entries := values.val }

@[rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::back"]
def alloc.collections.vec_deque.VecDeque.back
    {T A : Type} (deque : alloc.collections.vec_deque.VecDeque T A) :
    Result (Option T) :=
  ok deque.entries.getLast?

@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::contains"]
def alloc.collections.btree.set.BTreeSet.contains
    {T A Q : Type} (_cloneA : core.clone.Clone A)
    (borrow : core.borrow.Borrow T Q) (_ordT : core.cmp.Ord T)
    (ordQ : core.cmp.Ord Q) (set : alloc.collections.btree.set.BTreeSet T A)
    (query : Q) : Result Bool :=
  containsBorrowed borrow ordQ query set.entries

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::retain"]
def alloc.vec.Vec.retain
    {T : Type} (_allocator : Type) {F : Type}
    (fnMut : core.ops.function.FnMut F T Bool)
    (input : alloc.vec.Vec T) (state : F) : Result (alloc.vec.Vec T) := do
  let output ← MinervaExtract.retainList fnMut input.val state
  ok ⟨output.val, output.property.trans input.property⟩
