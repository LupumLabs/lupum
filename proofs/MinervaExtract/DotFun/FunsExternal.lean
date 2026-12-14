/- Executable primitive models for the extracted `DotFun::insert` proof.

   NonZero comparison reuses the Span lane's stated scalar model. BTreeMap
   lookup and insertion operate on the same list carrier and ordered split as
   the VersionVector lane. Correspondence with Rust core and alloc remains an
   explicit external-model assumption, not a theorem of this file. -/
import Aeneas
import DotFun.Types
import VersionVector.FunsExternal
import Station.FunsExternal

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva
open MinervaExtract (NonZeroModel)

set_option linter.dupNamespace false

namespace DotFun.CollectionModel

/-- Ordered membership search through a borrowed key view. The extracted call
    uses the identity borrow on Dot, but the generic signature matches alloc's
    external function exactly. -/
def containsBorrowed (borrow : core.borrow.Borrow K Q) (ord : core.cmp.Ord Q)
    (query : Q) : List (K × V) → Result Bool
  | [] => ok false
  | (heldKey, _) :: rest => do
      let heldQuery ← borrow.borrow heldKey
      let ordering ← ord.cmp query heldQuery
      match ordering with
      | .lt => ok false
      | .eq => ok true
      | .gt => containsBorrowed borrow ord query rest

end DotFun.CollectionModel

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

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::contains_key"]
def alloc.collections.btree.map.BTreeMap.contains_key
    {K : Type} {V : Type} {A : Type} {Q : Type} (_cloneA :
    core.clone.Clone A) (borrow : core.borrow.Borrow K Q)
    (_ordK : core.cmp.Ord K) (ordQ : core.cmp.Ord Q)
    (map : alloc.collections.btree.map.BTreeMap K V A) (query : Q) :
    Result Bool :=
  DotFun.CollectionModel.containsBorrowed borrow ordQ query map.entries
