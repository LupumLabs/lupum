import Aeneas.Std.Primitives

set_option maxHeartbeats 200000
set_option maxRecDepth 8192

namespace Minerva.Verification.AeneasFiniteRun

open _root_.Aeneas.Std
universe u v

/-- The actual one-step equation of `Aeneas.Std.loop`, with its recursive
    interpretation supplied as a parameter. This predicate neither defines a
    replacement loop nor names the existing partial-fixpoint constant. -/
def Unfolds {S : Type u} {B : Type v}
    (body : S → Result (ControlFlow S B)) (interpret : S → Result B) : Prop :=
  ∀ s, interpret s =
    match body s with
    | .ok (.cont next) => interpret next
    | .ok (.done value) => .ok value
    | .fail error => .fail error
    | .div => .div

/-- A supplied finite execution of complete body calls. Each frame records the
    actual input and complete body result. Failure carries exactly `Error`, as
    in the actual Aeneas type; no residual state is added to its result.

    There is no finite-divergence constructor. In particular, a bounded prefix
    of continues is not a terminal witness. -/
inductive FiniteRun {S : Type u} {B : Type v}
    (body : S → Result (ControlFlow S B)) :
    S → List (S × Result (ControlFlow S B)) → Result B → Prop where
  | done {s : S} {value : B}
      (body_eq : body s = .ok (.done value)) :
      FiniteRun body s [(s, .ok (.done value))] (.ok value)
  | failed {s : S} {error : Error}
      (body_eq : body s = .fail error) :
      FiniteRun body s [(s, .fail error)] (.fail error)
  | continued {s next : S}
      {trace : List (S × Result (ControlFlow S B))} {result : Result B}
      (body_eq : body s = .ok (.cont next))
      (tail : FiniteRun body next trace result) :
      FiniteRun body s ((s, .ok (.cont next)) :: trace) result

/-- Forward finite soundness for any interpretation satisfying the actual
    one-step equation. No leastness, determinism or termination premise is
    needed. The body equations are obligations about individual calls. -/
theorem finite_run_sound {S : Type u} {B : Type v}
    {body : S → Result (ControlFlow S B)} {interpret : S → Result B}
    (unfolds : Unfolds body interpret)
    {s : S} {trace : List (S × Result (ControlFlow S B))} {result : Result B}
    (run : FiniteRun body s trace result) : interpret s = result := by
  induction run with
  | done body_eq => rw [unfolds _, body_eq]
  | failed body_eq => rw [unfolds _, body_eq]
  | continued body_eq _ ih =>
      rw [unfolds _, body_eq]
      exact ih

theorem trace_nonempty {S : Type u} {B : Type v}
    {body : S → Result (ControlFlow S B)}
    {s : S} {trace : List (S × Result (ControlFlow S B))} {result : Result B}
    (run : FiniteRun body s trace result) : trace ≠ [] := by
  cases run <;> exact List.cons_ne_nil _ _

theorem result_ne_div {S : Type u} {B : Type v}
    {body : S → Result (ControlFlow S B)}
    {s : S} {trace : List (S × Result (ControlFlow S B))} {result : Result B}
    (run : FiniteRun body s trace result) : result ≠ .div := by
  induction run with
  | done _ => intro equality; cases equality
  | failed _ => intro equality; cases equality
  | continued _ _ ih => exact ih

end Minerva.Verification.AeneasFiniteRun

/-- info: 'Minerva.Verification.AeneasFiniteRun.Unfolds' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.Unfolds

/-- info: 'Minerva.Verification.AeneasFiniteRun.FiniteRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.FiniteRun

/-- info: 'Minerva.Verification.AeneasFiniteRun.finite_run_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.finite_run_sound

/-- info: 'Minerva.Verification.AeneasFiniteRun.trace_nonempty' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.trace_nonempty

/-- info: 'Minerva.Verification.AeneasFiniteRun.result_ne_div' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.result_ne_div
