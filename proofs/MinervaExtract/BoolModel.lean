import Aeneas

/-! Shared Boolean selection over an already evaluated value.
    Native evaluation and destruction remain conformance obligations. -/

open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

/-- [core::bool::{bool}::then_some]: `some` exactly when the guard holds. -/
@[rust_fun "core::bool::{bool}::then_some"]
def core.bool.Bool.then_some {T : Type} (b : Bool) (x : T) :
    Result (Option T) :=
  ok (if b then some x else none)
