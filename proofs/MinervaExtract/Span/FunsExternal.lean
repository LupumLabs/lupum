/- The external functions for the span extraction, defined by hand.

   The template (generated/FunsExternal_Template.lean) declares fourteen
   axioms. This file defines every function the theorems reach: the
   `then_some` helper, the `NonZeroU64Inner` clone, and the whole
   `NonZero` operation family, each dispatched through `NonZeroModel`
   (Span/Model.lean) so the generic signatures elaborate at the one used
   instance. Every definition is total and returns `ok`.

   Three externals stay axioms: the two `Hash` sinks and the `Debug`
   formatter. They serve only the derive impls, no theorem's call graph
   reaches them, and the per-theorem axiom check in Span/Proofs.lean is
   the gate that keeps it so. -/
import Aeneas
import Span.Types
import BoolModel
open Aeneas Aeneas.Std Result
open MinervaExtract (NonZeroModel)

set_option linter.dupNamespace false
open span

/-- [core::hash::impls::{impl core::hash::Hash for u64}::hash]: derive-only
    sink, outside every theorem's call graph. -/
axiom U64.Insts.CoreHashHash.hash
  {H : Type} (HasherInst : core.hash.Hasher H) : Std.U64 → H → Result H

/-- [core::hash::impls::{impl core::hash::Hash for u32}::hash]: derive-only
    sink, outside every theorem's call graph. -/
axiom U32.Insts.CoreHashHash.hash
  {H : Type} (HasherInst : core.hash.Hasher H) : Std.U32 → H → Result H

/-- [core::num::niche_types::{impl Clone for NonZeroU64Inner}::clone]. -/
@[rust_fun
  "core::num::niche_types::{core::clone::Clone<core::num::niche_types::NonZeroU64Inner>}::clone"]
def core.num.niche_types.NonZeroU64Inner.Insts.CoreCloneClone.clone
    (x : core.num.niche_types.NonZeroU64Inner) :
    Result core.num.niche_types.NonZeroU64Inner :=
  ok x

/-- [core::num::nonzero::{impl Debug for NonZero}::fmt]: derive-only sink,
    outside every theorem's call graph. -/
axiom core.num.nonzero.NonZero.Insts.CoreFmtDebug.fmt
  {T : Type} {Clause0_NonZeroInner : Type} (ZeroablePrimitiveInst :
  core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner) (fmtDebugInst :
  core.fmt.Debug T) :
  core.num.nonzero.NonZero T Clause0_NonZeroInner → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- [core::num::nonzero::{impl PartialEq for NonZero}::eq]. -/
@[rust_fun
  "core::num::nonzero::{core::cmp::PartialEq<core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>, core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>>}::eq"]
def core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq
    {T : Type} {Clause0_NonZeroInner : Type} (ZeroablePrimitiveInst :
    core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    [m : NonZeroModel T Clause0_NonZeroInner] (cmpPartialEqInst :
    core.cmp.PartialEq T T)
    (a b : core.num.nonzero.NonZero T Clause0_NonZeroInner) : Result Bool :=
  ok (m.beq a b)

/-- [core::num::nonzero::{impl PartialOrd for NonZero}::le]. -/
@[rust_fun
  "core::num::nonzero::{core::cmp::PartialOrd<core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>, core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>>}::le"]
def core.num.nonzero.NonZero.Insts.CoreCmpPartialOrdNonZero.le
    {T : Type} {Clause0_NonZeroInner : Type} (ZeroablePrimitiveInst :
    core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    [m : NonZeroModel T Clause0_NonZeroInner] (cmpPartialOrdInst :
    core.cmp.PartialOrd T T)
    (a b : core.num.nonzero.NonZero T Clause0_NonZeroInner) : Result Bool :=
  ok (m.ble a b)

/-- [core::num::nonzero::{impl PartialOrd for NonZero}::gt]. -/
@[rust_fun
  "core::num::nonzero::{core::cmp::PartialOrd<core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>, core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>>}::gt"]
def core.num.nonzero.NonZero.Insts.CoreCmpPartialOrdNonZero.gt
    {T : Type} {Clause0_NonZeroInner : Type} (ZeroablePrimitiveInst :
    core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    [m : NonZeroModel T Clause0_NonZeroInner] (cmpPartialOrdInst :
    core.cmp.PartialOrd T T)
    (a b : core.num.nonzero.NonZero T Clause0_NonZeroInner) : Result Bool :=
  ok (m.bgt a b)

/-- [core::num::nonzero::{impl Ord for NonZero}::cmp]. -/
@[rust_fun
  "core::num::nonzero::{core::cmp::Ord<core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>>}::cmp"]
def core.num.nonzero.NonZero.Insts.CoreCmpOrd.cmp
    {T : Type} {Clause0_NonZeroInner : Type} (ZeroablePrimitiveInst :
    core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    [m : NonZeroModel T Clause0_NonZeroInner] (cmpOrdInst : core.cmp.Ord T)
    (a b : core.num.nonzero.NonZero T Clause0_NonZeroInner) :
    Result Ordering :=
  ok (m.cmp a b)

/-- [core::num::nonzero::{impl Ord for NonZero}::max]. -/
@[rust_fun
  "core::num::nonzero::{core::cmp::Ord<core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>>}::max"]
def core.num.nonzero.NonZero.Insts.CoreCmpOrd.max
    {T : Type} {Clause0_NonZeroInner : Type} (ZeroablePrimitiveInst :
    core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    [m : NonZeroModel T Clause0_NonZeroInner] (cmpOrdInst : core.cmp.Ord T)
    (a b : core.num.nonzero.NonZero T Clause0_NonZeroInner) :
    Result (core.num.nonzero.NonZero T Clause0_NonZeroInner) :=
  ok (m.max a b)

/-- [core::num::nonzero::{impl Ord for NonZero}::min]. -/
@[rust_fun
  "core::num::nonzero::{core::cmp::Ord<core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>>}::min"]
def core.num.nonzero.NonZero.Insts.CoreCmpOrd.min
    {T : Type} {Clause0_NonZeroInner : Type} (ZeroablePrimitiveInst :
    core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    [m : NonZeroModel T Clause0_NonZeroInner] (cmpOrdInst : core.cmp.Ord T)
    (a b : core.num.nonzero.NonZero T Clause0_NonZeroInner) :
    Result (core.num.nonzero.NonZero T Clause0_NonZeroInner) :=
  ok (m.min a b)

/-- [core::num::nonzero::{impl Hash for NonZero}::hash]: derive-only sink,
    outside every theorem's call graph. -/
axiom core.num.nonzero.NonZero.Insts.CoreHashHash.hash
  {T : Type} {H : Type} {Clause0_NonZeroInner : Type} (ZeroablePrimitiveInst :
  core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner) (hashHashInst :
  core.hash.Hash T) (hashHasherInst : core.hash.Hasher H) :
  core.num.nonzero.NonZero T Clause0_NonZeroInner → H → Result H

/-- [core::num::nonzero::{NonZero}::new]: `some` exactly on nonzero input. -/
@[rust_fun
  "core::num::nonzero::{core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>}::new"]
def core.num.nonzero.NonZero.new
    {T : Type} {Clause0_NonZeroInner : Type} (ZeroablePrimitiveInst :
    core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    [m : NonZeroModel T Clause0_NonZeroInner] (t : T) :
    Result (Option (core.num.nonzero.NonZero T Clause0_NonZeroInner)) :=
  ok (m.mk? t)

/-- [core::num::nonzero::{NonZero}::get]: the carried value. -/
@[rust_fun
  "core::num::nonzero::{core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>}::get"]
def core.num.nonzero.NonZero.get
    {T : Type} {Clause0_NonZeroInner : Type} (ZeroablePrimitiveInst :
    core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    [m : NonZeroModel T Clause0_NonZeroInner]
    (x : core.num.nonzero.NonZero T Clause0_NonZeroInner) : Result T :=
  ok (m.denote x)
