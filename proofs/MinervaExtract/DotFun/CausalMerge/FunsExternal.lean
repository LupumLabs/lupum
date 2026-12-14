/- Executable contracts for the two newly reached collection operations.
Native collection/loan/lifecycle and translation adequacy remain independent. -/
import DotFun.CausalMerge.Types
import DotFun.FunsExternal
import Station.FunsExternal

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

set_option linter.dupNamespace false

namespace DotFun.CausalMerge.CollectionModel

/-- Execute the selected mutable-value callback in source order, threading its
state and keeping the value written back by each successful call. -/
def retainEntries {F K V : Type}
    (callback : core.ops.function.FnMut_MutArgs_21 F K V Bool) :
    F → List (K × V) → Result (List (K × V))
  | _, [] => ok []
  | state, (key, value) :: rest => do
      let (keep, state, updated) ← callback.call_mut state (key, value)
      let retained ← retainEntries callback state rest
      if keep then ok ((key, updated) :: retained) else ok retained

end DotFun.CausalMerge.CollectionModel

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::retain"]
def alloc.collections.btree.map.BTreeMap.retain
    {K V A F : Type} (_cloneA : core.clone.Clone A) (_ord : core.cmp.Ord K)
    (callback : core.ops.function.FnMut_MutArgs_21 F K V Bool)
    (map : alloc.collections.btree.map.BTreeMap K V A) (state : F) :
    Result (alloc.collections.btree.map.BTreeMap K V A) := do
  let entries ← DotFun.CausalMerge.CollectionModel.retainEntries callback state map.entries
  ok { entries }

@[rust_fun
  "alloc::collections::btree::map::entry::{alloc::collections::btree::map::entry::Entry<'a, @K, @V, @A>}::or_insert_with"]
def alloc.collections.btree.map.entry.Entry.or_insert_with
    {K V A F : Type} (ord : core.cmp.Ord K) (cloneA : core.clone.Clone A)
    (callback : core.ops.function.FnOnce F Unit V)
    (cursor : alloc.collections.btree.map.entry.Entry K V A) (state : F) :
    Result (V × (V → alloc.collections.btree.map.entry.Entry K V A)) :=
  match cursor with
  | .Occupied held =>
      alloc.collections.btree.map.entry.Entry.or_insert ord cloneA cursor held.value
  | .Vacant _ => do
      let value ← callback.call_once state ()
      alloc.collections.btree.map.entry.Entry.or_insert ord cloneA cursor value

/- Closed metadata naming repair changes only these external names. Their
definitions are aliases of the existing canonical iterator contracts. -/
namespace minerva

abbrev alloc.collections.btree.map.ExcludedTraitImpl_9.into_iter :=
  @SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter

abbrev alloc.collections.btree.map.ExcludedTraitImpl_11.next :=
  @alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next

end minerva
