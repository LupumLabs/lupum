import Helly.Alma.Extracted.Types

/-! Native collection operations reuse canonical list carriers. Iterator wrappers
are extracted; adequacy of the underlying native tree walk is not asserted. -/

open Aeneas Aeneas.Std Result

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::iter"]
def alloc.collections.btree.map.BTreeMap.iter
    {K V A : Type} (_allocator : core.clone.Clone A)
    (map : alloc.collections.btree.map.BTreeMap K V A) :
    Result (alloc.collections.btree.map.Iter K V) :=
  ok ⟨map.entries⟩
