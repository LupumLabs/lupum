/- Shared collection carriers and executable models, independent of extracted programs.
   List representations do not establish native collection adequacy. -/
import Aeneas
import VersionVector.TypesExternal

open Aeneas Aeneas.Std Result ControlFlow Error

set_option linter.dupNamespace false

/-- Ordered entries; canonicality is established by each consumer. -/
@[rust_type "alloc::collections::btree::set::BTreeSet"]
structure alloc.collections.btree.set.BTreeSet
    (T : Type) (_A : Type) where
  entries : List T

/-- Remaining ordered-set iteration schedule. -/
@[rust_type "alloc::collections::btree::set::Iter"]
structure alloc.collections.btree.set.Iter (T : Type) where
  remaining : List T

namespace MinervaExtract.CollectionModel

def compareLists (ord : core.cmp.Ord T) : List T → List T → Result Ordering
  | [], [] => ok .eq
  | [], _ :: _ => ok .lt
  | _ :: _, [] => ok .gt
  | left :: lefts, right :: rights => do
      let ordering ← ord.cmp left right
      match ordering with
      | .eq => compareLists ord lefts rights
      | result => ok result

def listEq (partialEq : core.cmp.PartialEq T T) : List T → List T → Result Bool
  | [], [] => ok true
  | left :: lefts, right :: rights => do
      let equal ← partialEq.eq left right
      if equal then listEq partialEq lefts rights else ok false
  | _, _ => ok false

def insertSet (ord : core.cmp.Ord T) (entry : T) :
    List T → Result (Bool × List T)
  | [] => ok (true, [entry])
  | held :: rest => do
      let ordering ← ord.cmp entry held
      match ordering with
      | .lt => ok (true, entry :: held :: rest)
      | .eq => ok (false, held :: rest)
      | .gt =>
          let (inserted, following) ← insertSet ord entry rest
          ok (inserted, held :: following)

end MinervaExtract.CollectionModel

namespace MinervaExtract

/-- Executes a stateful retain predicate in source order. -/
def retainList {T F : Type} (fnMut : core.ops.function.FnMut F T Bool)
    (input : List T) (state : F) :
    Result { output : List T // output.length ≤ input.length } :=
  match input with
  | [] => ok ⟨[], by simp⟩
  | head :: tail => do
      let (keep, next) ← fnMut.call_mut state head
      let output ← retainList fnMut tail next
      if keep then
        ok ⟨head :: output.val, by simpa using Nat.succ_le_succ output.property⟩
      else
        ok ⟨output.val, output.property.trans (Nat.le_succ tail.length)⟩

end MinervaExtract

open MinervaExtract.CollectionModel

@[rust_fun "alloc::vec::{core::cmp::Ord<alloc::vec::Vec<@T>>}::cmp"]
def alloc.vec.Vec.Insts.CoreCmpOrd.cmp {T : Type} (_A : Type)
    (ord : core.cmp.Ord T) (left right : alloc.vec.Vec T) : Result Ordering :=
  compareLists ord left.val right.val

/-- Normal-return model; unwind state and native destructor effects are not represented. -/
@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::retain"]
def alloc.collections.btree.set.BTreeSet.retain {T A F : Type}
    (_cloneA : core.clone.Clone A) (_ord : core.cmp.Ord T)
    (predicate : core.ops.function.FnMut F T Bool)
    (set : alloc.collections.btree.set.BTreeSet T A) (state : F) :
    Result (alloc.collections.btree.set.BTreeSet T A) := do
  let output ← MinervaExtract.retainList predicate set.entries state
  ok { entries := output.val }

@[rust_fun
  "alloc::collections::btree::set::{core::cmp::PartialEq<alloc::collections::btree::set::BTreeSet<@T, @A>, alloc::collections::btree::set::BTreeSet<@T, @A>>}::eq"]
def alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet.eq
    {T A : Type} (partialEq : core.cmp.PartialEq T T)
    (_cloneA : core.clone.Clone A)
    (left right : alloc.collections.btree.set.BTreeSet T A) : Result Bool :=
  listEq partialEq left.entries right.entries

/-- Value-level clone model; native clone effects require a separate interpretation. -/
@[rust_fun
  "alloc::collections::btree::set::{core::clone::Clone<alloc::collections::btree::set::BTreeSet<@T, @A>>}::clone"]
def alloc.collections.btree.set.BTreeSet.Insts.CoreCloneClone.clone
    {T A : Type} (_cloneT : core.clone.Clone T) (_cloneA : core.clone.Clone A)
    (set : alloc.collections.btree.set.BTreeSet T A) :
    Result (alloc.collections.btree.set.BTreeSet T A) :=
  ok set

@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, alloc::alloc::Global>}::new"]
def alloc.collections.btree.set.BTreeSetTGlobal.new
    (T : Type) : Result (alloc.collections.btree.set.BTreeSet T Global) :=
  ok { entries := [] }

@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::len"]
def alloc.collections.btree.set.BTreeSet.len
    {T A : Type} (_cloneA : core.clone.Clone A)
    (set : alloc.collections.btree.set.BTreeSet T A) : Result Std.Usize :=
  if within : set.entries.length ≤ Std.Usize.max then
    ok (Std.Usize.ofNatCore set.entries.length (by scalar_tac))
  else
    fail maximumSizeExceeded

@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::insert"]
def alloc.collections.btree.set.BTreeSet.insert
    {T A : Type} (_cloneA : core.clone.Clone A) (ord : core.cmp.Ord T)
    (set : alloc.collections.btree.set.BTreeSet T A) (entry : T) :
    Result (Bool × alloc.collections.btree.set.BTreeSet T A) := do
  let (inserted, entries) ← insertSet ord entry set.entries
  ok (inserted, { entries := entries })

@[rust_fun
  "alloc::collections::btree::set::{core::iter::traits::collect::IntoIterator<&'a alloc::collections::btree::set::BTreeSet<@T, @A>, &'a @T, alloc::collections::btree::set::Iter<'a, @T>>}::into_iter"]
def SharedABTreeSet.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
    {T A : Type} (_cloneA : core.clone.Clone A)
    (set : alloc.collections.btree.set.BTreeSet T A) :
    Result (alloc.collections.btree.set.Iter T) :=
  ok { remaining := set.entries }

@[rust_fun
  "alloc::collections::btree::set::{core::iter::traits::iterator::Iterator<alloc::collections::btree::set::Iter<'a, @T>, &'a @T>}::next"]
def alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
    {T : Type} (iter : alloc.collections.btree.set.Iter T) :
    Result (Option T × alloc.collections.btree.set.Iter T) :=
  match iter.remaining with
  | [] => ok (none, iter)
  | entry :: rest => ok (some entry, { remaining := rest })

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::keys"]
def alloc.collections.btree.map.BTreeMap.keys
    {K V A : Type} (_cloneA : core.clone.Clone A)
    (map : alloc.collections.btree.map.BTreeMap K V A) :
    Result (alloc.collections.btree.map.Keys K V) :=
  ok { remaining := map.entries.map Prod.fst }

@[rust_fun
  "alloc::collections::btree::map::{impl core::iter::traits::iterator::Iterator<&'a K> for alloc::collections::btree::map::Keys<'a, K, V>}::next"]
def alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next
    {K V : Type} (iter : alloc.collections.btree.map.Keys K V) :
    Result (Option K × alloc.collections.btree.map.Keys K V) :=
  match iter.remaining with
  | [] => ok (none, iter)
  | key :: rest => ok (some key, { remaining := rest })
