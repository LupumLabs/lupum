/- Executable map-value iterator and conversion models for the Scholia anchor read. -/
import Scholia.Types
import ResultModel
import OptionModel
import Span.Model
import Station.FunsExternal

open Aeneas Aeneas.Std Result ControlFlow Error
open MinervaExtract (NonZeroModel)
open minerva

set_option linter.dupNamespace false

@[rust_fun
  "core::num::nonzero::{core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>}::new"]
def core.num.nonzero.NonZero.new
    {T : Type} {Clause0_NonZeroInner : Type} (_zeroable :
    core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    [model : NonZeroModel T Clause0_NonZeroInner] (value : T) :
    Result (Option (core.num.nonzero.NonZero T Clause0_NonZeroInner)) :=
  ok (model.mk? value)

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
