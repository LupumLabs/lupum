import DotFun.Agreement.Types
import DotFun.Funs

open Aeneas Aeneas.Std Result
open alloc.collections.btree.map
open minerva.metis

namespace minerva.Agreement

/- This generator supplies the full dictionary to the default methods.
   Eq's field check is the no-op default. The comparison uses partial_cmp. -/
@[trait_default]
def core.cmp.Eq.assert_fields_are_eq.default {T : Type} (_ : core.cmp.Eq T) (_ : T) :
    Result Unit := ok ()

@[trait_default]
def core.cmp.PartialOrd.le.default {T U : Type} (ord : core.cmp.PartialOrd T U) :
    T → U → Result Bool :=
  core.cmp.PartialOrd.le_body ord.partial_cmp

def core.mem.drop {T : Type} (_ : T) : Result Unit := ok ()

def SharedADotFun.Insts.CoreIterTraitsCollectIntoIteratorPairDotSharedAVDotFunIter.into_iter
    {V : Type} (store : dot_fun.DotFun V) : Result (metis.dot_fun.iter.DotFunIter V) :=
  ok ⟨store.entries.entries⟩

abbrev metis.dot_fun.iter.DotFunIter.Insts.CoreIterTraitsIteratorIteratorPairDotSharedAV.next
    {V : Type} (iter : metis.dot_fun.iter.DotFunIter V) :=
  Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next iter

/- The generated cursor has a private namespace. Keep the canonical entry
   model and transport its backward function along the constructor renaming. -/
def alloc.collections.btree.map.BTreeMap.entry {K V A : Type}
    (cl : core.clone.Clone A) (ord : core.cmp.Ord K) (m : BTreeMap K V A) (key : K) :
    Result (alloc.collections.btree.map.entry.Entry K V A ×
      (alloc.collections.btree.map.entry.Entry K V A → BTreeMap K V A)) := do
  let (slot, back) ← _root_.alloc.collections.btree.map.BTreeMap.entry cl ord m key
  ok ((match slot with | .Vacant s => .Vacant s | .Occupied s => .Occupied s),
    fun changed => back (match changed with | .Vacant s => .Vacant s | .Occupied s => .Occupied s))

def splitEntries {K V Q : Type} (ord : core.cmp.Ord Q) (borrow : core.borrow.Borrow K Q)
    (cut : Q) : List (K × V) → Result (List (K × V) × List (K × V))
  | [] => ok ([], [])
  | row :: rest => do
    let key ← borrow.borrow row.1
    let order ← ord.cmp key cut
    match order with
    | .lt =>
      let (before, after) ← splitEntries ord borrow cut rest
      ok (row :: before, after)
    | _ => ok ([], row :: rest)

/-- Return the suffix and write the strict prefix back to the receiver. -/
def alloc.collections.btree.map.BTreeMap.split_off {K V A Q : Type}
    (_ : core.clone.Clone A) (ord : core.cmp.Ord Q) (borrow : core.borrow.Borrow K Q)
    (_ : core.cmp.Ord K) (_ : core.clone.Clone A) (m : BTreeMap K V A) (cut : Q) :
    Result (BTreeMap K V A × BTreeMap K V A) := do
  let (before, after) ← splitEntries ord borrow cut m.entries
  ok (⟨after⟩, ⟨before⟩)

end minerva.Agreement
