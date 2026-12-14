/- Executable collection and nonzero operations shared by the Station contacts. -/
import CollectionModel
import Aeneas
import Station.Types
import Span.Model
import VersionVector.FunsExternal
import ScalarLiterals

open Aeneas Aeneas.Std Result ControlFlow Error
open MinervaExtract (NonZeroModel)
open minerva

set_option linter.dupNamespace false

@[rust_const
  "core::num::nonzero::{core::num::nonzero::NonZero<u64, core::num::niche_types::NonZeroU64Inner>}::MIN"]
def core.num.nonzero.NonZeroU64NonZeroU64Inner.MIN :
    Result core.num.niche_types.NonZeroU64Inner := ok ⟨MinervaExtract.ScalarLiterals.oneU64, by decide⟩

@[rust_fun
  "core::num::nonzero::{core::num::nonzero::NonZero<u64, core::num::niche_types::NonZeroU64Inner>}::saturating_add"]
def core.num.nonzero.NonZeroU64NonZeroU64Inner.saturating_add
    (value : core.num.niche_types.NonZeroU64Inner) (offset : Std.U64) :
    Result core.num.niche_types.NonZeroU64Inner :=
  ok ⟨core.num.U64.saturating_add value.val offset, by
    have positive := value.property
    simp only [core.num.U64.saturating_add, UScalar.saturating_add,
      UScalar.val, BitVec.toNat_ofNat]
    norm_num [U64.max_eq, UScalarTy.numBits]
    omega⟩

namespace Station.CollectionModel

/-- Ordered membership without a borrowed-key conversion. -/
def contains (ord : core.cmp.Ord T) (query : T) : List T → Result Bool
  | [] => ok false
  | held :: rest => do
      let ordering ← ord.cmp query held
      match ordering with
      | .lt => ok false
      | .eq => ok true
      | .gt => contains ord query rest

/-- Observe membership through the set's borrowed ordered lookup. -/
def containsBorrowed (borrow : core.borrow.Borrow T Q) (ord : core.cmp.Ord Q)
    (query : Q) : List T → Result Bool
  | [] => ok false
  | held :: rest => do
      let heldQuery ← borrow.borrow held
      let ordering ← ord.cmp query heldQuery
      match ordering with
      | .eq => ok true
      | _ => containsBorrowed borrow ord query rest

/-- Remove the ordered-set entry equal to `query`, retaining all others. -/
def removeBorrowed (borrow : core.borrow.Borrow T Q) (ord : core.cmp.Ord Q)
    (query : Q) : List T → Result (Bool × List T)
  | [] => ok (false, [])
  | held :: rest => do
      let heldQuery ← borrow.borrow held
      let ordering ← ord.cmp query heldQuery
      match ordering with
      | .eq => ok (true, rest)
      | _ =>
          let (removed, following) ← removeBorrowed borrow ord query rest
          ok (removed, held :: following)

/-- Return entries at or above `query`, then the below-query receiver remainder. -/
def splitOffBorrowed (borrow : core.borrow.Borrow T Q) (ord : core.cmp.Ord Q)
    (query : Q) : List T → Result (List T × List T)
  | [] => ok ([], [])
  | held :: rest => do
      let heldQuery ← borrow.borrow held
      let ordering ← ord.cmp query heldQuery
      match ordering with
      | .gt =>
          let (split, retained) ← splitOffBorrowed borrow ord query rest
          ok (split, held :: retained)
      | _ => ok (held :: rest, [])

/-- Insert `count` consecutive machine words into the ordered carrier. -/
def insertU64Range (entries : List Std.U64) (current : Std.U64) :
    (count : Nat) → Result (List Std.U64)
  | 0 => ok entries
  | count + 1 => do
      let (_, entries) ← MinervaExtract.CollectionModel.insertSet core.cmp.OrdU64 current entries
      if count = 0 then
        ok entries
      else
        let next ← current + 1#u64
        insertU64Range entries next count

/-- Retain the left entries also present in the right ordered carrier. -/
def intersection (ord : core.cmp.Ord T) (right : List T) :
    List T → Result (List T)
  | [] => ok []
  | entry :: rest => do
      let present ← contains ord entry right
      let retained ← intersection ord right rest
      if present then ok (entry :: retained) else ok retained

/-- Whether an entry lies above the lower range bound. -/
def aboveLowerBound (ord : core.cmp.Ord K) (borrow : core.borrow.Borrow T K)
    (bound : core.ops.range.Bound K) (entry : T) : Result Bool := do
  let value ← borrow.borrow entry
  match bound with
  | .Unbounded => ok true
  | .Included lower => do
      let ordering ← ord.cmp value lower
      match ordering with
      | .lt => ok false
      | _ => ok true
  | .Excluded lower => do
      let ordering ← ord.cmp value lower
      match ordering with
      | .gt => ok true
      | _ => ok false

/-- Whether an entry lies below the upper range bound. -/
def belowUpperBound (ord : core.cmp.Ord K) (borrow : core.borrow.Borrow T K)
    (bound : core.ops.range.Bound K) (entry : T) : Result Bool := do
  let value ← borrow.borrow entry
  match bound with
  | .Unbounded => ok true
  | .Included upper => do
      let ordering ← ord.cmp value upper
      match ordering with
      | .gt => ok false
      | _ => ok true
  | .Excluded upper => do
      let ordering ← ord.cmp value upper
      match ordering with
      | .lt => ok true
      | _ => ok false

/-- Select the entries inside two explicit range bounds. -/
def selectRange (ord : core.cmp.Ord K) (borrow : core.borrow.Borrow T K)
    (lower upper : core.ops.range.Bound K) : List T → Result (List T)
  | [] => ok []
  | entry :: rest => do
      let aboveLower ← aboveLowerBound ord borrow lower entry
      let belowUpper ← belowUpperBound ord borrow upper entry
      let selected ← selectRange ord borrow lower upper rest
      if aboveLower && belowUpper then ok (entry :: selected) else ok selected

end Station.CollectionModel

namespace Station.MapModel

/-- Split an ordered map carrier around a borrowed query. -/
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

end Station.MapModel

@[rust_fun
  "alloc::collections::btree::set::{core::default::Default<alloc::collections::btree::set::BTreeSet<@T, alloc::alloc::Global>>}::default"]
def alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default
    (T : Type) : Result (alloc.collections.btree.set.BTreeSet T Global) :=
  ok { entries := [] }

@[rust_fun
  "alloc::collections::btree::map::entry::{alloc::collections::btree::map::entry::Entry<'a, @K, @V, @A>}::or_default"]
def alloc.collections.btree.map.entry.Entry.or_default
    {K V A : Type} (ord : core.cmp.Ord K) (defaultV : core.default.Default V)
    (cloneA : core.clone.Clone A)
    (cursor : alloc.collections.btree.map.entry.Entry K V A) :
    Result (V × (V → alloc.collections.btree.map.entry.Entry K V A)) := do
  let value ← defaultV.default
  alloc.collections.btree.map.entry.Entry.or_insert ord cloneA cursor value

@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeInclusive<@T>, @T>}::start_bound"]
def core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound
    {T : Type} (range : core.ops.range.RangeInclusive T) :
    Result (core.ops.range.Bound T) :=
  ok (.Included range.start)

@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeInclusive<@T>, @T>}::end_bound"]
def core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound
    {T : Type} (range : core.ops.range.RangeInclusive T) :
    Result (core.ops.range.Bound T) :=
  ok (.Included range.«end»)

@[rust_fun "core::option::{core::option::Option<@T>}::map_or_else"]
def core.option.Option.map_or_else
    {T U D F : Type} (defaultFn : core.ops.function.FnOnce D Unit U)
    (presentFn : core.ops.function.FnOnce F T U)
    (value : Option T) (default : D) (present : F) : Result U :=
  match value with
  | none => defaultFn.call_once default ()
  | some entry => presentFn.call_once present entry

@[rust_fun
  "core::num::niche_types::{core::clone::Clone<core::num::niche_types::NonZeroU64Inner>}::clone"]
def core.num.niche_types.NonZeroU64Inner.Insts.CoreCloneClone.clone
    (value : core.num.niche_types.NonZeroU64Inner) :
    Result core.num.niche_types.NonZeroU64Inner :=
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
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::clear"]
def alloc.collections.btree.set.BTreeSet.clear
    {T A : Type} (_cloneA : core.clone.Clone A) (_cloneAAgain : core.clone.Clone A)
    (_set : alloc.collections.btree.set.BTreeSet T A) :
    Result (alloc.collections.btree.set.BTreeSet T A) :=
  ok { entries := [] }

@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::contains"]
def alloc.collections.btree.set.BTreeSet.contains
    {T A Q : Type} (_cloneA : core.clone.Clone A)
    (borrow : core.borrow.Borrow T Q) (_ordT : core.cmp.Ord T)
    (ordQ : core.cmp.Ord Q) (set : alloc.collections.btree.set.BTreeSet T A)
    (query : Q) : Result Bool :=
  Station.CollectionModel.containsBorrowed borrow ordQ query set.entries

@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::intersection"]
def alloc.collections.btree.set.BTreeSet.intersection
    {T A : Type} (_cloneA : core.clone.Clone A) (ord : core.cmp.Ord T)
    (left right : alloc.collections.btree.set.BTreeSet T A) :
    Result (alloc.collections.btree.set.Intersection T A) := do
  let remaining ← Station.CollectionModel.intersection ord right.entries left.entries
  ok { remaining := remaining }

@[rust_fun
  "alloc::collections::btree::set::{core::iter::traits::iterator::Iterator<alloc::collections::btree::set::Intersection<'a, @T, @A>, &'a @T>}::next"]
def alloc.collections.btree.set.Intersection.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
    {T A : Type} (_ord : core.cmp.Ord T) (_cloneA : core.clone.Clone A)
    (iter : alloc.collections.btree.set.Intersection T A) :
    Result (Option T × alloc.collections.btree.set.Intersection T A) :=
  match iter.remaining with
  | [] => ok (none, iter)
  | entry :: rest => ok (some entry, { remaining := rest })

@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::range"]
def alloc.collections.btree.set.BTreeSet.range
    {T A K R : Type} (_cloneA : core.clone.Clone A) (ordK : core.cmp.Ord K)
    (borrow : core.borrow.Borrow T K) (_ordT : core.cmp.Ord T)
    (bounds : core.ops.range.RangeBounds R K)
    (set : alloc.collections.btree.set.BTreeSet T A) (range : R) :
    Result (alloc.collections.btree.set.Range T) := do
  let lower ← bounds.start_bound range
  let upper ← bounds.end_bound range
  let remaining ←
    Station.CollectionModel.selectRange ordK borrow lower upper set.entries
  ok { remaining := remaining }

@[rust_fun
  "alloc::collections::btree::set::{core::iter::traits::iterator::Iterator<alloc::collections::btree::set::Range<'a, @T>, &'a @T>}::next"]
def alloc.collections.btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
    {T : Type} (iter : alloc.collections.btree.set.Range T) :
    Result (Option T × alloc.collections.btree.set.Range T) :=
  match iter.remaining with
  | [] => ok (none, iter)
  | entry :: rest => ok (some entry, { remaining := rest })

@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::remove"]
def alloc.collections.btree.set.BTreeSet.remove
    {T A Q : Type} (_cloneA : core.clone.Clone A)
    (borrow : core.borrow.Borrow T Q) (_ordT : core.cmp.Ord T)
    (ordQ : core.cmp.Ord Q) (set : alloc.collections.btree.set.BTreeSet T A)
    (query : Q) : Result (Bool × alloc.collections.btree.set.BTreeSet T A) := do
  let (removed, entries) ←
    Station.CollectionModel.removeBorrowed borrow ordQ query set.entries
  ok (removed, { entries := entries })

@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::is_empty"]
def alloc.collections.btree.set.BTreeSet.is_empty
    {T A : Type} (_cloneA : core.clone.Clone A)
    (set : alloc.collections.btree.set.BTreeSet T A) : Result Bool :=
  ok set.entries.isEmpty

@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::last"]
def alloc.collections.btree.set.BTreeSet.last
    {T A : Type} (_cloneA : core.clone.Clone A) (_ord : core.cmp.Ord T)
    (set : alloc.collections.btree.set.BTreeSet T A) : Result (Option T) :=
  ok set.entries.getLast?

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::get_mut"]
def alloc.collections.btree.map.BTreeMap.get_mut
    {K V A Q : Type} (_cloneA : core.clone.Clone A)
    (borrow : core.borrow.Borrow K Q) (_ordK : core.cmp.Ord K)
    (ordQ : core.cmp.Ord Q)
    (map : alloc.collections.btree.map.BTreeMap K V A) (query : Q) :
    Result (Option V × (Option V → alloc.collections.btree.map.BTreeMap K V A)) := do
  let (before, found, after) ←
    Station.MapModel.seekBorrowed borrow ordQ query map.entries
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
  let (before, found, after) ←
    Station.MapModel.seekBorrowed borrow ordQ query map.entries
  match found with
  | none => ok (none, map)
  | some (_, value) => ok (some value, { entries := before ++ after })

@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::split_off"]
def alloc.collections.btree.set.BTreeSet.split_off
    {T A Q : Type} (_cloneA : core.clone.Clone A) (ordQ : core.cmp.Ord Q)
    (borrow : core.borrow.Borrow T Q) (_ordT : core.cmp.Ord T)
    (_cloneAAgain : core.clone.Clone A)
    (set : alloc.collections.btree.set.BTreeSet T A) (query : Q) :
    Result (alloc.collections.btree.set.BTreeSet T A ×
      alloc.collections.btree.set.BTreeSet T A) := do
  let (split, retained) ←
    Station.CollectionModel.splitOffBorrowed borrow ordQ query set.entries
  ok ({ entries := split }, { entries := retained })

@[rust_fun
  "alloc::collections::btree::set::{core::iter::traits::collect::Extend<alloc::collections::btree::set::BTreeSet<@T, @A>, @T>}::extend"]
def alloc.collections.btree.set.BTreeSet.Insts.CoreIterTraitsCollectExtend.extend
    (_ord : core.cmp.Ord Std.U64) (_cloneA : core.clone.Clone Global)
    (_intoIterator : core.iter.traits.collect.IntoIterator
      (core.ops.range.RangeInclusive Std.U64) Std.U64
      (core.ops.range.RangeInclusive Std.U64))
    (set : alloc.collections.btree.set.BTreeSet Std.U64 Global)
    (input : core.ops.range.RangeInclusive Std.U64) :
    Result (alloc.collections.btree.set.BTreeSet Std.U64 Global) := do
  if input.exhausted || input.«end».val < input.start.val then
    ok set
  else
    let count := input.«end».val - input.start.val + 1
    let entries ←
      Station.CollectionModel.insertU64Range set.entries input.start count
    ok { entries := entries }
