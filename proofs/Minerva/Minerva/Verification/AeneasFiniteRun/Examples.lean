import Minerva.Verification.AeneasFiniteRun.Core
import Aeneas.Std.Core.Result

set_option maxHeartbeats 200000
set_option maxRecDepth 8192

namespace Minerva.Verification.AeneasFiniteRun.Examples

open _root_.Aeneas.Std

/- Finite fixtures on the actual carriers. These are not implementations or
   witnesses for any acquired assembly/helper body. -/
def successBody (s : Nat) : Result (ControlFlow Nat (List Nat)) :=
  match s with
  | 0 => .ok (.cont 1)
  | 1 => .ok (.cont 2)
  | _ => .ok (.done [7, 2, 3, 5])

def successTrace : List (Nat × Result (ControlFlow Nat (List Nat))) :=
  [(0, .ok (.cont 1)), (1, .ok (.cont 2)),
    (2, .ok (.done [7, 2, 3, 5]))]

theorem success_witness :
    FiniteRun successBody 0 successTrace (.ok [7, 2, 3, 5]) :=
  .continued rfl (.continued rfl (.done rfl))

theorem exact_success (interpret : Nat → Result (List Nat))
    (unfolds : Unfolds successBody interpret) :
    interpret 0 = .ok [7, 2, 3, 5] :=
  finite_run_sound unfolds success_witness

def failureBody (s : Nat) : Result (ControlFlow Nat (List Nat)) :=
  match s with
  | 0 => .ok (.cont 1)
  | 1 => .ok (.cont 2)
  | _ => .fail .integerOverflow

def failureTrace : List (Nat × Result (ControlFlow Nat (List Nat))) :=
  [(0, .ok (.cont 1)), (1, .ok (.cont 2)), (2, .fail .integerOverflow)]

theorem failure_witness :
    FiniteRun failureBody 0 failureTrace (.fail .integerOverflow) :=
  .continued rfl (.continued rfl (.failed rfl))

theorem exact_outer_failure (interpret : Nat → Result (List Nat))
    (unfolds : Unfolds failureBody interpret) :
    interpret 0 = .fail .integerOverflow :=
  finite_run_sound unfolds failure_witness

/-- This is the existing Aeneas interpretation of Rust's result enum. -/
abbrev RustOutcome := core.result.Result (List Nat) Nat

def innerErrBody (s : Nat) : Result (ControlFlow Nat RustOutcome) :=
  match s with
  | 0 => .ok (.cont 1)
  | _ => .ok (.done (.Err 37))

def innerErrTrace : List (Nat × Result (ControlFlow Nat RustOutcome)) :=
  [(0, .ok (.cont 1)), (1, .ok (.done (.Err 37)))]

theorem inner_err_witness :
    FiniteRun innerErrBody 0 innerErrTrace (.ok (.Err 37)) :=
  .continued rfl (.done rfl)

theorem exact_inner_err (interpret : Nat → Result RustOutcome)
    (unfolds : Unfolds innerErrBody interpret) :
    interpret 0 = .ok (.Err 37) :=
  finite_run_sound unfolds inner_err_witness

theorem inner_err_not_outer_failure (error : Error) :
    (Result.ok (core.result.Result.Err 37 : RustOutcome)) ≠ Result.fail error := by
  intro equality
  cases equality

theorem inner_err_not_div :
    (Result.ok (core.result.Result.Err 37 : RustOutcome)) ≠ Result.div := by
  intro equality
  cases equality

theorem truncated_continue_not_terminal :
    ¬ FiniteRun successBody 0 [(0, .ok (.cont 1))] (.ok [7, 2, 3, 5]) := by
  intro run
  cases run with
  | continued _ tail => exact trace_nonempty tail rfl

theorem finite_witness_cannot_certify_div
    (trace : List (Nat × Result (ControlFlow Nat (List Nat)))) :
    ¬ FiniteRun successBody 0 trace .div := by
  intro run
  exact result_ne_div run rfl

end Minerva.Verification.AeneasFiniteRun.Examples

/-- info: 'Minerva.Verification.AeneasFiniteRun.Examples.successBody' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.Examples.successBody

/-- info: 'Minerva.Verification.AeneasFiniteRun.Examples.successTrace' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.Examples.successTrace

/-- info: 'Minerva.Verification.AeneasFiniteRun.Examples.success_witness' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.Examples.success_witness

/-- info: 'Minerva.Verification.AeneasFiniteRun.Examples.exact_success' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.Examples.exact_success

/-- info: 'Minerva.Verification.AeneasFiniteRun.Examples.failureBody' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.Examples.failureBody

/-- info: 'Minerva.Verification.AeneasFiniteRun.Examples.failureTrace' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.Examples.failureTrace

/-- info: 'Minerva.Verification.AeneasFiniteRun.Examples.failure_witness' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.Examples.failure_witness

/-- info: 'Minerva.Verification.AeneasFiniteRun.Examples.exact_outer_failure' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.Examples.exact_outer_failure

/-- info: 'Minerva.Verification.AeneasFiniteRun.Examples.RustOutcome' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.Examples.RustOutcome

/-- info: 'Minerva.Verification.AeneasFiniteRun.Examples.innerErrBody' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.Examples.innerErrBody

/-- info: 'Minerva.Verification.AeneasFiniteRun.Examples.innerErrTrace' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.Examples.innerErrTrace

/-- info: 'Minerva.Verification.AeneasFiniteRun.Examples.inner_err_witness' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.Examples.inner_err_witness

/-- info: 'Minerva.Verification.AeneasFiniteRun.Examples.exact_inner_err' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.Examples.exact_inner_err

/-- info: 'Minerva.Verification.AeneasFiniteRun.Examples.inner_err_not_outer_failure' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.Examples.inner_err_not_outer_failure

/-- info: 'Minerva.Verification.AeneasFiniteRun.Examples.inner_err_not_div' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.Examples.inner_err_not_div

/-- info: 'Minerva.Verification.AeneasFiniteRun.Examples.truncated_continue_not_terminal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.Examples.truncated_continue_not_terminal

/-- info: 'Minerva.Verification.AeneasFiniteRun.Examples.finite_witness_cannot_certify_div' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.Examples.finite_witness_cannot_certify_div
