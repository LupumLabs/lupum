import VersionVector.TypesExternal

/-!
Ordered-map equality follows the pinned Rust length check and iterator schedule.
Native BTreeMap representation adequacy remains outside this primitive model.
-/

open Aeneas Aeneas.Std Result

namespace Helly.Alma.MapEquality

def entries {K V : Type} (keys : core.cmp.PartialEq K K)
    (values : core.cmp.PartialEq V V) : List (K × V) → List (K × V) → Result Bool
  | [], [] => ok true
  | (key, value) :: rest, (otherKey, otherValue) :: otherRest => do
      let sameKey ← keys.eq key otherKey
      if sameKey then
        let sameValue ← values.eq value otherValue
        if sameValue then entries keys values rest otherRest else ok false
      else ok false
  | _, _ => ok false

def compare {K V A : Type} (keys : core.cmp.PartialEq K K)
    (values : core.cmp.PartialEq V V)
    (left right : alloc.collections.btree.map.BTreeMap K V A) : Result Bool :=
  if left.entries.length = right.entries.length then
    entries keys values left.entries right.entries
  else ok false

end Helly.Alma.MapEquality

@[rust_fun
  "alloc::collections::btree::map::{core::cmp::PartialEq<alloc::collections::btree::map::BTreeMap<@K, @V, @A>, alloc::collections::btree::map::BTreeMap<@K, @V, @A>>}::eq"]
def alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap.eq
    {K V A : Type} (keys : core.cmp.PartialEq K K) (values : core.cmp.PartialEq V V)
    (_allocator : core.clone.Clone A)
    (left right : alloc.collections.btree.map.BTreeMap K V A) : Result Bool :=
  Helly.Alma.MapEquality.compare keys values left right
