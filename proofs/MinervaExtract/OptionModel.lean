/- Optional payload operations preserve the supplied implementation's effects. -/
import Aeneas

open Aeneas Aeneas.Std Result

@[rust_fun "core::option::{core::option::Option<@T>}::filter"]
def core.option.Option.filter {T P : Type}
    (predicate : core.ops.function.FnOnce P T Bool) (value : Option T)
    (operation : P) : Result (Option T) :=
  match value with
  | none => ok none
  | some value => do
      let keep ← predicate.call_once operation value
      ok (if keep then some value else none)

@[rust_fun
  "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type} (value : Option T) :
    Result (core.ops.control_flow.ControlFlow (Option core.convert.Infallible) T) :=
  match value with
  | none => ok (.Break none)
  | some value => ok (.Continue value)

@[rust_fun
  "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<core::convert::Infallible>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
    (T : Type) (residual : Option core.convert.Infallible) : Result (Option T) :=
  match residual with
  | none => ok none
  | some impossible => nomatch impossible

@[rust_fun "core::option::{core::option::Option<@T>}::map_or"]
def core.option.Option.map_or {T U F : Type}
    (apply : core.ops.function.FnOnce F T U) (value : Option T) (fallback : U)
    (f : F) : Result U :=
  match value with
  | none => ok fallback
  | some value => apply.call_once f value

@[rust_fun
  "core::option::{core::cmp::PartialEq<core::option::Option<@T>, core::option::Option<@T>>}::eq"]
def core.option.Option.Insts.CoreCmpPartialEqOption.eq {T : Type}
    (equal : core.cmp.PartialEq T T) (left right : Option T) : Result Bool :=
  match left, right with
  | none, none => ok true
  | some left, some right => equal.eq left right
  | _, _ => ok false

@[rust_fun "core::option::{core::option::Option<@T>}::map"]
def core.option.Option.map {T U F : Type}
    (apply : core.ops.function.FnOnce F T U) (value : Option T) (f : F) :
    Result (Option U) :=
  match value with
  | none => ok none
  | some value => do
      let mapped ← apply.call_once f value
      ok (some mapped)

@[rust_fun "core::option::{core::clone::Clone<core::option::Option<@T>>}::clone"]
def core.option.Option.Insts.CoreCloneClone.clone
    {T : Type} (cloneT : core.clone.Clone T) (value : Option T) :
    Result (Option T) :=
  match value with
  | none => ok none
  | some value => do
      let cloned ← cloneT.clone value
      ok (some cloned)

@[rust_fun "core::option::{core::option::Option<@T>}::and_then"]
def core.option.Option.and_then
    {T U F : Type} (call : core.ops.function.FnOnce F T (Option U))
    (value : Option T) (closure : F) : Result (Option U) :=
  match value with
  | none => ok none
  | some present => call.call_once closure present

@[rust_fun "core::option::{core::option::Option<@T>}::ok_or"]
def core.option.Option.ok_or {T E : Type} (value : Option T) (error : E) :
    Result (core.result.Result T E) :=
  ok (match value with | none => .Err error | some value => .Ok value)

@[rust_fun "core::option::{core::option::Option<@T>}::is_some_and"]
def core.option.Option.is_some_and
    {T F : Type} (fnOnce : core.ops.function.FnOnce F T Bool)
    (value : Option T) (state : F) : Result Bool :=
  match value with
  | none => ok false
  | some value => fnOnce.call_once state value

@[rust_fun "core::option::{core::option::Option<@T>}::as_ref"]
def core.option.Option.as_ref {T : Type} (value : Option T) :
    Result (Option T) :=
  ok value

@[rust_fun "core::option::{core::cmp::Ord<core::option::Option<@T>>}::cmp"]
def core.option.Option.Insts.CoreCmpOrd.cmp {T : Type}
    (ord : core.cmp.Ord T) (left right : Option T) : Result Ordering :=
  match left, right with
  | none, none => ok .eq
  | none, some _ => ok .lt
  | some _, none => ok .gt
  | some left, some right => ord.cmp left right
