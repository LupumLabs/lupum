/- Executable result combinators and postcondition laws. -/
import Aeneas.Std.Core.Result
import Aeneas.Std.Core.Ops
import Aeneas.Std.Primitives
import Aeneas.Std.WP

open Aeneas Aeneas.Std Result

namespace MinervaExtract.ResultModel

/-- Conjunction preserves an exact executable result specification. -/
theorem spec_and {T : Type} {result : Result T}
    {left right : WP.Post T}
    (leftSpec : WP.spec result left) (rightSpec : WP.spec result right) :
    WP.spec result (fun value => left value ∧ right value) := by
  unfold WP.spec WP.theta WP.wp_return at *
  cases result <;> simp_all

end MinervaExtract.ResultModel

@[rust_fun "core::result::{core::result::Result<@T, @E>}::ok"]
def core.result.Result.ok {T E : Type} (result : core.result.Result T E) :
    Result (Option T) :=
  match result with
  | .Ok value => Aeneas.Std.Result.ok (some value)
  | .Err _ => Aeneas.Std.Result.ok none

@[rust_fun "core::result::{core::result::Result<@T, @E>}::unwrap_or"]
def core.result.Result.unwrap_or {T E : Type}
    (result : core.result.Result T E) (fallback : T) : Result T :=
  match result with
  | .Ok value => Aeneas.Std.Result.ok value
  | .Err _ => Aeneas.Std.Result.ok fallback

@[rust_fun "core::result::{core::result::Result<@T, @E>}::map_err"]
def core.result.Result.map_err
    {T E F O : Type} (fnOnce : core.ops.function.FnOnce O E F)
    (result : core.result.Result T E) (operation : O) :
    Result (core.result.Result T F) :=
  match result with
  | .Ok value => Aeneas.Std.Result.ok (.Ok value)
  | .Err error => do
      let mapped ← fnOnce.call_once operation error
      Aeneas.Std.Result.ok (.Err mapped)

/-! The shared specification law introduces only propositional extensionality. -/

/-- info: 'MinervaExtract.ResultModel.spec_and' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.ResultModel.spec_and
