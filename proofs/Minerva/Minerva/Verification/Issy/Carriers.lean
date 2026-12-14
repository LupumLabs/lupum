import Issy.Carriers.Funs

/-!
Value transfer in the actual Aeneas output, for every external guard carrier.
No lock acquisition, release, exclusion, lifetime, or liveness law is assumed.
-/

namespace Minerva.Verification.Issy.Carriers

open Aeneas Aeneas.Std
open _root_.Issy.Carriers

variable (Guard : Type → Type)

theorem move_poison_preserves
    (error : std.sync.poison.PoisonError (Guard Bool)) :
    move_poisoned_guard Guard error = .ok error := rfl

theorem move_poison_retains_payload
    (error : std.sync.poison.PoisonError (Guard Bool)) :
    (do
      let returned ← move_poisoned_guard Guard error
      pure returned.data) = Result.ok error.data := rfl

theorem swap_returns (first second : Guard Bool) :
    swap_guards Guard first second = .ok (second, first) := rfl

theorem swap_twice_returns (first second : Guard Bool) :
    (do
      let (left, right) ← swap_guards Guard first second
      swap_guards Guard left right) = Result.ok (first, second) := rfl

theorem relay_preserves
    (result : core.result.Result (Guard Bool) (std.sync.poison.PoisonError (Guard Bool))) :
    relay_lock_result Guard result = .ok result := by
  cases result <;> rfl

theorem relay_error_retains_payload
    (error : std.sync.poison.PoisonError (Guard Bool)) :
    relay_lock_result Guard (.Err error) = .ok (.Err error) := rfl

end Minerva.Verification.Issy.Carriers

/-- info: 'Minerva.Verification.Issy.Carriers.move_poison_preserves' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Carriers.move_poison_preserves

/-- info: 'Minerva.Verification.Issy.Carriers.move_poison_retains_payload' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Carriers.move_poison_retains_payload

/-- info: 'Minerva.Verification.Issy.Carriers.swap_returns' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Carriers.swap_returns

/-- info: 'Minerva.Verification.Issy.Carriers.swap_twice_returns' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Carriers.swap_twice_returns

/-- info: 'Minerva.Verification.Issy.Carriers.relay_preserves' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Carriers.relay_preserves

/-- info: 'Minerva.Verification.Issy.Carriers.relay_error_retains_payload' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Carriers.relay_error_retains_payload
