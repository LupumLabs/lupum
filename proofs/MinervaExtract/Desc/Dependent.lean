import Desc.Result

open Aeneas Aeneas.Std Result
open affectio
open MinervaExtract.ResultModel

namespace Desc.DependentResult

open RunResult

/-- A rule constructs data from the actual source derivation, not an advertised result type. -/
abbrev Rule (request : Request) (initial : desc.State) (P : Success → Type) :=
  ∀ success, RunState request.program request.env initial success.outcome success.claim.state → P success

def certify (P : Success → Type) (r : RunComputation)
    (witness : ∀ success after, normalize r = ok (.Ok success, after) → P success) :
    Computation (Sigma P) :=
  match hr : normalize r with
  | .ok (.Ok success, after) => ok (.Ok ⟨success, witness success after hr⟩, after)
  | .ok (.Err stop, after) => ok (.Err stop, after)
  | .fail error => fail error
  | .div => div

theorem certify_project (P : Success → Type) (r : RunComputation)
    (witness : ∀ success after, normalize r = ok (.Ok success, after) → P success) :
    State.mapValue Sigma.fst (certify P r witness) = normalize r := by
  unfold certify
  generalize hr : normalize r = result at witness ⊢
  cases result with
  | fail _ => rfl
  | div => rfl
  | ok pair => rcases pair with ⟨result, after⟩; cases result <;> rfl

theorem certify_return (P : Success → Type) (r : RunComputation)
    (witness : ∀ success after, normalize r = ok (.Ok success, after) → P success)
    (success : Success) (after : desc.Store) (returned : normalize r = ok (.Ok success, after)) :
    certify P r witness = ok (.Ok ⟨success, witness success after returned⟩, after) := by
  unfold certify
  generalize hr : normalize r = result at witness returned ⊢
  cases returned
  rfl

def interpret {request : Request} {origin : Claim} {frame : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (h : RunJudgment request.program request.env origin frame before r)
    (rule : Rule request origin.state P) : Computation (Sigma P) :=
  certify P r (fun success _ returned =>
    rule success ((success_post h returned).returned_state success.returned))

/-- Projection retains every raw outcome, state, trace, and failure branch. -/
theorem interpret_erases {request : Request} {origin : Claim} {frame : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (h : RunJudgment request.program request.env origin frame before r)
    (rule : Rule request origin.state P) :
    restore (State.mapValue Sigma.fst (interpret h rule)) = r := by
  rw [interpret, certify_project, restore_normalize h]

theorem interpret_post {request : Request} {origin : Claim} {frame : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (h : RunJudgment request.program request.env origin frame before r)
    (rule : Rule request origin.state P) {packet : Sigma P} {after : desc.Store}
    (returned : interpret h rule = ok (.Ok packet, after)) :
    RunPost request.program request.env origin frame before after packet.1.outcome packet.1.raw.2 := by
  have projection : State.mapValue Sigma.fst (interpret h rule) = normalize r :=
    certify_project P r _
  rw [returned] at projection
  exact success_post h projection.symm

/-- Copying the result's data does not duplicate its selected resource occurrence. -/
theorem interpret_owns {request : Request} {origin : Claim} {frame : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (h : RunJudgment request.program request.env origin frame before r)
    (rule : Rule request origin.state P) {packet : Sigma P} {after : desc.Store}
    (returned : interpret h rule = ok (.Ok packet, after)) :
    Owns after (packet.1.claim :: frame) ∧ resourceId packet.1.claim.handle = resourceId origin.handle :=
  (interpret_post h rule returned).returned_owns packet.1.returned

/-- The target family and its tail may depend on the complete preceding return. -/
theorem extendTail_erases {P : Success → Type} {T : Computation (Sigma P) → Type}
    {B : (r : Computation (Sigma P)) → T r → Type}
    (k : ∀ packet after (t : T (ok (.Ok packet, after))),
      Computation (B (ok (.Ok packet, after)) t))
    (erase : ∀ r t, B r t → Success) (next : desc.Outcome → desc.State → Request)
    (agrees : ∀ packet after t,
      restore (State.mapValue (erase (ok (.Ok packet, after)) t) (k packet after t)) =
        desc.Store.run after (next packet.1.outcome packet.1.claim.state).program packet.1.claim.handle
          (next packet.1.outcome packet.1.claim.state).env)
    (r : Computation (Sigma P)) (t : T r) :
    restore (State.mapValue (erase r t) (State.extendTail k r t)) =
      thenRun (restore (State.mapValue Sigma.fst r)) (runNext next) := by
  cases r with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨result, after⟩
    cases result with
    | Ok packet =>
      change restore (State.mapValue (erase _ t) (k packet after t)) =
        thenRun (ok (.Ok packet.1.raw, after)) (runNext next)
      simp only [Success.raw]
      rw [thenRun_success _ _ _ packet.1.tag]
      simp only [runNext, packet.1.resource]
      exact agrees packet after t
    | Err stop =>
      cases stop with
      | startup _ => rfl
      | protocol outcome renewed tag =>
        exact (thenRun_stopped outcome renewed after tag (runNext next)).symm

theorem interpret_extend_erases {request : Request} {origin : Claim} {frame : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (h : RunJudgment request.program request.env origin frame before r)
    (rule : Rule request origin.state P) {T : Computation (Sigma P) → Type}
    {B : (r : Computation (Sigma P)) → T r → Type}
    (k : ∀ packet after (t : T (ok (.Ok packet, after))),
      Computation (B (ok (.Ok packet, after)) t))
    (erase : ∀ r t, B r t → Success) (next : desc.Outcome → desc.State → Request)
    (agrees : ∀ packet after t,
      restore (State.mapValue (erase (ok (.Ok packet, after)) t) (k packet after t)) =
        desc.Store.run after (next packet.1.outcome packet.1.claim.state).program packet.1.claim.handle
          (next packet.1.outcome packet.1.claim.state).env)
    (t : T (interpret h rule)) :
    restore (State.mapValue (erase _ t) (State.extendTail k (interpret h rule) t)) =
      thenRun r (runNext next) := by
  rw [extendTail_erases k erase next agrees, interpret_erases h rule]

/-- Equal raw calls alone do not identify data-bearing interpretation witnesses. -/
theorem interpret_congr {left right : Request} {origin : Claim} {frame : List Claim}
    {before : desc.Store} {P : Success → Type} {r s : RunComputation}
    (same : r = s)
    (hl : RunJudgment left.program left.env origin frame before r)
    (hr : RunJudgment right.program right.env origin frame before s)
    (leftRule : Rule left origin.state P) (rightRule : Rule right origin.state P)
    (compatible : ∀ success lp rp, leftRule success lp = rightRule success rp) :
    interpret hl leftRule = interpret hr rightRule := by
  subst s
  unfold interpret
  congr 1
  funext success after returned
  exact compatible success _ _

theorem interpret_reindex {request mapped : Request} {origin : Claim} {frame : List Claim}
    {before : desc.Store} {P : Success → Type} {sigma : Slice desc.Term}
    (hs : Substitution mapped.program.arity request.program.arity sigma)
    (hm : Reindexed mapped.program.arity sigma request.program mapped.program)
    (henv : request.env = hs.environment mapped.env mapped.environment)
    (h : RunJudgment request.program request.env origin frame before
      (desc.Store.run before request.program origin.handle request.env))
    (mappedH : RunJudgment mapped.program mapped.env origin frame before
      (desc.Store.run before mapped.program origin.handle mapped.env))
    (rule : Rule request origin.state P) (mappedRule : Rule mapped origin.state P)
    (compatible : ∀ success mp rp, mappedRule success mp = rule success rp) :
    interpret mappedH mappedRule = interpret h rule := by
  apply interpret_congr (leftRule := mappedRule) (rightRule := rule) _ mappedH h compatible
  rw [store_run_reindex hs (admitted_scoped request.admitted) hm mapped.env mapped.environment, ← henv]

end Desc.DependentResult

/-- info: 'Desc.DependentResult.Rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentResult.Rule

/-- info: 'Desc.DependentResult.certify' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.DependentResult.certify

/-- info: 'Desc.DependentResult.certify_project' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.DependentResult.certify_project

/-- info: 'Desc.DependentResult.certify_return' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.DependentResult.certify_return

/-- info: 'Desc.DependentResult.interpret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentResult.interpret

/-- info: 'Desc.DependentResult.interpret_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentResult.interpret_erases

/-- info: 'Desc.DependentResult.interpret_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentResult.interpret_post

/-- info: 'Desc.DependentResult.interpret_owns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentResult.interpret_owns

/-- info: 'Desc.DependentResult.extendTail_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentResult.extendTail_erases

/-- info: 'Desc.DependentResult.interpret_extend_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentResult.interpret_extend_erases

/-- info: 'Desc.DependentResult.interpret_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentResult.interpret_congr

/-- info: 'Desc.DependentResult.interpret_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentResult.interpret_reindex
