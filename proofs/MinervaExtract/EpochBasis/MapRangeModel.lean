/- Ordered map-range observations for valid bounds; tree shape and comparison traces are not modeled. -/
import Station.FunsExternal

open Aeneas Aeneas.Std Result
open minerva

@[rust_type "alloc::collections::btree::map::Range"]
structure alloc.collections.btree.map.Range (K V : Type) where
  remaining : List (K × V)

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::range"]
def alloc.collections.btree.map.BTreeMap.range
    {K V A T R : Type} (_clone : core.clone.Clone A) (ord : core.cmp.Ord T)
    (borrow : core.borrow.Borrow K T) (_keyOrd : core.cmp.Ord K)
    (bounds : core.ops.range.RangeBounds R T)
    (map : alloc.collections.btree.map.BTreeMap K V A) (range : R) :
    Result (alloc.collections.btree.map.Range K V) := do
  let lower ← bounds.start_bound range
  let upper ← bounds.end_bound range
  let pairBorrow : core.borrow.Borrow (K × V) T := {
    borrow := fun pair => borrow.borrow pair.1 }
  let remaining ← Station.CollectionModel.selectRange ord pairBorrow lower upper map.entries
  ok ⟨remaining⟩

@[rust_fun
  "alloc::collections::btree::map::{core::iter::traits::iterator::Iterator<alloc::collections::btree::map::Range<'a, @K, @V>, (&'a @K, &'a @V)>}::next"]
def alloc.collections.btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
    {K V : Type} (iter : alloc.collections.btree.map.Range K V) :
    Result (Option (K × V) × alloc.collections.btree.map.Range K V) :=
  match iter.remaining with
  | [] => ok (none, iter)
  | pair :: rest => ok (some pair, ⟨rest⟩)
