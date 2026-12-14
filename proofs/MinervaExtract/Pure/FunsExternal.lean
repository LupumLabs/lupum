/- External functions for the pure have-set wire extraction.

   The generated decoder reaches none of these declarations. They belong to
   derives or the canonical encoder. The shared-vector iterator has an
   executable model; derive-only operations remain axioms. The decoder
   theorem's axiom guard enforces that boundary. -/
import Aeneas
import Pure.Types
import ResultModel

open Aeneas Aeneas.Std Result ControlFlow Error
open pure

set_option linter.dupNamespace false

/-- Tuple formatting is derive-only. -/
@[rust_fun "core::fmt::{core::fmt::Debug<(@U, @T)>}::fmt"]
axiom Pair.Insts.CoreFmtDebug.fmt
  {U : Type} {T : Type} (DebugInst : core.fmt.Debug U)
  (DebugInst1 : core.fmt.Debug T) :
  (U × T) → core.fmt.Formatter →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- Triple formatting is derive-only. -/
@[rust_fun "core::fmt::{core::fmt::Debug<(@V, @U, @T)>}::fmt"]
axiom TupleVUT.Insts.CoreFmtDebug.fmt
  {V : Type} {U : Type} {T : Type} (DebugInst : core.fmt.Debug V)
  (DebugInst1 : core.fmt.Debug U) (DebugInst2 : core.fmt.Debug T) :
  (V × U × T) → core.fmt.Formatter →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- Pair equality is derive-only. -/
@[rust_fun "core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::eq"]
axiom Pair.Insts.CoreCmpPartialEqPair.eq
  {U : Type} {T : Type} (cmpPartialEqInst : core.cmp.PartialEq U U)
  (cmpPartialEqInst1 : core.cmp.PartialEq T T) :
  (U × T) → (U × T) → Result Bool

/-- Triple equality is derive-only. -/
@[rust_fun
  "core::tuple::{core::cmp::PartialEq<(@V, @U, @T), (@V, @U, @T)>}::eq"]
axiom TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq
  {V : Type} {U : Type} {T : Type} (cmpPartialEqInst : core.cmp.PartialEq V V)
  (cmpPartialEqInst1 : core.cmp.PartialEq U U)
  (cmpPartialEqInst2 : core.cmp.PartialEq T T) :
  (V × U × T) → (V × U × T) → Result Bool

/-- Shared-vector iteration occurs only in the canonical encoder. -/
@[rust_fun
  "alloc::vec::{core::iter::traits::collect::IntoIterator<&'a alloc::vec::Vec<@T>, &'a @T, core::slice::iter::Iter<'a, @T>>}::into_iter"]
def SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
  {T : Type} (_A : Type) (values : alloc.vec.Vec T) :
  Result (core.slice.iter.Iter T) :=
  ok ⟨alloc.vec.Vec.deref values, 0⟩

@[step]
theorem SharedAVec.into_iter.spec {T : Type} (A : Type)
    (values : alloc.vec.Vec T) :
    SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
      A values ⦃ iter => iter.slice.val = values.val ∧ iter.i = 0 ⦄ := by
  simp [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
    alloc.vec.Vec.deref, WP.spec_ok]

/-- info: 'SharedAVec.into_iter.spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SharedAVec.into_iter.spec
